#!/usr/bin/env python3
"""Check the source distribution without compiling or downloading dependencies."""

import argparse
import hashlib
import json
import re
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VENDOR = ROOT / "vendor"
UPSTREAM = "7f5a7d03d63d9769172f17350bbe8303996e5b53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)\s*$", re.MULTILINE)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(file):
    return file.read_text(encoding="utf-8")


def check_dependencies():
    require(read(ROOT / "lean-toolchain").strip() == TOOLCHAIN, "Unexpected Lean version")
    manifest = json.loads(read(ROOT / "lake-manifest.json"))
    for package in manifest["packages"]:
        require(package["type"] == "git" and re.fullmatch("[a-f0-9]{40}", package["rev"]),
                f"Dependency is not pinned: {package['name']}")
    direct = [p for p in manifest["packages"] if not p["inherited"]]
    require(len(direct) == 1 and direct[0]["name"] == "mathlib"
            and direct[0]["rev"] == MATHLIB and direct[0]["inputRev"] == MATHLIB
            and direct[0]["url"] == "https://github.com/leanprover-community/mathlib4",
            "Unexpected direct dependency")
    require(f'rev = "{MATHLIB}"' in read(ROOT / "lakefile.toml"), "Mathlib pin mismatch")


def check_vendor(archive):
    files = sorted((VENDOR / "ConstructibleUniverse").rglob("*.lean")) + [VENDOR / "LICENSE"]
    require(len(files) == 250, "Expected 249 upstream Lean files and one license")
    entries = []
    for file in files:
        digest = hashlib.sha256(file.read_bytes()).hexdigest()
        entries.append(f"{digest}  {file.relative_to(ROOT).as_posix()}\n")
    require("".join(entries) == read(VENDOR / "SHA256SUMS"), "Vendored digest mismatch")
    require((VENDOR / "LICENSE").read_bytes() == (ROOT / "LICENSE").read_bytes(),
            "Check the Apache 2.0 licenses")
    if archive:
        # Read only the expected regular files, without extracting the archive.
        with tarfile.open(archive, "r:gz") as tar:
            for file in files:
                name = f"lean-constructible-universe-{UPSTREAM}/{file.relative_to(VENDOR).as_posix()}"
                entry = tar.getmember(name)
                require(entry.isfile() and tar.extractfile(entry).read() == file.read_bytes(),
                        f"Upstream differs: {name}")


def check_graph():
    graph = {}
    mathlib = set()
    for top in ROOT.iterdir():
        if top.name in {".lake", ".git"}:
            continue
        for file in top.rglob("*.lean") if top.is_dir() else [top]:
            if file.suffix != ".lean":
                continue
            base = VENDOR if VENDOR in file.parents else ROOT
            name = ".".join(file.relative_to(base).with_suffix("").parts)
            require(name not in graph and not file.is_symlink(), f"Ambiguous module: {name}")
            body = read(file)
            # An early diagnostic. TorontoAudit checks the actual elaborated declarations.
            require(not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b", body),
                    f"Review possible placeholder or native proof in {name}")
            graph[name] = set()
            for dep in IMPORT.findall(body):
                if dep.startswith("Mathlib."):
                    mathlib.add(dep)
                elif not dep.startswith("Lean."):
                    graph[name].add(dep)
    seen, todo = set(), ["TorontoAudit"]
    while todo:
        name = todo.pop()
        require(name in graph, f"Missing local import: {name}")
        if name not in seen:
            seen.add(name)
            todo.extend(graph[name])
    require(seen == set(graph), f"Sources outside the audit: {sorted(graph.keys() - seen)}")
    require(len(seen) == 385, f"Expected 385 Lean files, found {len(seen)}")
    return sorted(mathlib)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", nargs="?", type=Path, help="Upstream .tar.gz for byte comparison")
    parser.add_argument("--mathlib", action="store_true", help="Print only Mathlib import names")
    args = parser.parse_args()
    check_dependencies()
    check_vendor(args.archive)
    modules = check_graph()
    if args.mathlib:
        print(*modules, sep="\n")
        return
    print(f"Checked 385 Lean files, {len(modules)} direct Mathlib imports and all dependency pins.")
    if args.archive:
        print(f"All 249 upstream modules and the license match {UPSTREAM}.")


if __name__ == "__main__":
    main()
