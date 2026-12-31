# Constructible universe

This directory contains 249 unchanged Lean files from Zike Liu's
[The Constructible Universe in Lean 4](https://github.com/05-02-07/lean-constructible-universe/tree/7f5a7d03d63d9769172f17350bbe8303996e5b53),
together with the original [Apache 2.0 license](LICENSE). The selection is
the transitive closure of the upstream imports in the project, including
the additional consistency check in [TorontoAudit.lean](../TorontoAudit.lean).

| Item | Value |
| --- | --- |
| Commit | `7f5a7d03d63d9769172f17350bbe8303996e5b53` |
| [Upstream source archive](https://codeload.github.com/05-02-07/lean-constructible-universe/tar.gz/7f5a7d03d63d9769172f17350bbe8303996e5b53) SHA-256 | `13465edd18011805c72499274e2bc4aa5bb6738810223d47f23eb2f3ee7e7003` |
| File digests | [SHA256SUMS](SHA256SUMS), relative to the repository root |

From the repository root, run `python3 scripts/check_sources.py` to verify
the checked-in files. Supply the path to the source archive as an optional
argument to compare the files directly with the upstream release.

The upstream project targeted Lean 4.33.0-rc1. This project builds the
selected sources with Lean 4.33.1 and the Mathlib revision in
[the manifest](../lake-manifest.json). The newer toolchain prints style
suggestions in some upstream files. Their original headers and proofs are
preserved.
