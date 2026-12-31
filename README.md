# The Hausdorff Toronto problem is independent of ZFC

[![Lean proof](https://github.com/RayjunWang/Toronto-Independence/actions/workflows/lean.yml/badge.svg)](https://github.com/RayjunWang/Toronto-Independence/actions/workflows/lean.yml)
[![Source integrity](https://github.com/RayjunWang/Toronto-Independence/actions/workflows/source.yml/badge.svg)](https://github.com/RayjunWang/Toronto-Independence/actions/workflows/source.yml)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue)](LICENSE)

A space is **Toronto** if it is homeomorphic to every subspace of the same
cardinality. Can a Hausdorff Toronto space be **nondiscrete**? This Lean 4
development constructs two models of first-order ZFC. One contains such a
space. In the other, every Hausdorff Toronto space is discrete.

The [main theorem](TorontoIndependence/ModelChecks.lean) uses Mathlib's
semantic consequence relation.

```lean
theorem independence :
    ¬ (Theory.ZFC ⊨ᵇ existence) ∧ ¬ (Theory.ZFC ⊨ᵇ existence.not)
```

Here [`existence`](TorontoIndependence/Statement/Sentence.lean) is a sentence in
the language of membership. [`existence_iff`](TorontoIndependence/TopologyChecks.lean)
proves that, in each full set universe `ZFSet.{u}`, it says exactly

```lean
∃ (X : Type u) (_t : TopologicalSpace X),
  T2Space X ∧ IsToronto X ∧ ¬ DiscreteTopology X
```

The word *nondiscrete* matters. [Every discrete space is Toronto](TorontoIndependence/WhyNondiscrete.lean).
The two models are constructed in Lean's metatheory. The theorem makes no
assumption about the ambient continuum function or the existence of a
generic filter. It leaves open which side holds in the ambient universe.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and Git. A standard clone
includes all Toronto proofs and the selected constructibility sources. Lake
fetches Lean, Mathlib and its pinned dependencies. No submodules, private
files or earlier research archives are needed.

```sh
git clone https://github.com/RayjunWang/Toronto-Independence.git
cd Toronto-Independence
lake exe cache get
lake --no-cache build
lake env leanchecker --fresh --verbose TorontoAudit
```

For a smaller download, replace `lake exe cache get` with
`python3 scripts/check_sources.py --mathlib | xargs lake exe cache get`
on Linux or macOS. The same script without flags checks the import closure,
dependency pins and [vendored file hashes](vendor/SHA256SUMS) offline.

- The compiler is [Lean 4.33.1](lean-toolchain). [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) is pinned in [lake-manifest.json](lake-manifest.json).
- [TorontoAudit.lean](TorontoAudit.lean) traverses every declaration in all
  384 local and vendored modules it imports. It rejects new axioms and
  dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
  Run `lake env lean TorontoAudit.lean` to display the reports again.
- The final command replays the proof and its imports, including Mathlib,
  in an empty Lean kernel environment. Successful replay exits with code 0.
  Some unchanged upstream files produce style suggestions on Lean 4.33.1.

## Read the proof

Start with [the review guide](REVIEW.md) for the translation between
topology, the set-theoretic sentence and the two models. The full informal
argument is in the [Left to Solve submission](https://github.com/lefttosolve2/open-math-agents/issues/418475).
Independent mathematical review is pending.

| Question | Start here |
| --- | --- |
| What counts as a Toronto space? | [Ordinary topology](TorontoIndependence/Statement/Topology.lean) and [the interpretation lemma](TorontoIndependence/Statement/ReadSentence.lean) |
| Where is ZFC defined? | [The membership language](vendor/ConstructibleUniverse/ModelTheory/SetTheory/Basic.lean), [ZF](vendor/ConstructibleUniverse/ModelTheory/SetTheory/ZF.lean) and [choice](vendor/ConstructibleUniverse/ModelTheory/SetTheory/ZFC.lean) |
| Why does GCH rule out examples? | [The cardinal obstruction](TorontoIndependence/Topology/TorontoGCH.lean) |
| Which model has no example? | [The diagonal subspace in the constructible universe](TorontoIndependence/Models/PDiagonal.lean) |
| Which model has an example? | [The Boolean matrix](TorontoIndependence/Forcing/TTruth.lean) and [the quotient model](TorontoIndependence/Models/ZToronto.lean) |
| Where is the original discreteness formulation? | [The combined theorem](TorontoIndependence/Models/PIndependence.lean) and [a second ZFC formulation](TorontoIndependence/Models/PExternal.lean) |

In a Lean file in this project, inspect the results with

```lean
import TorontoIndependence

#check TorontoIndependence.existence_iff
#check TorontoIndependence.model_without_example
#check TorontoIndependence.model_with_example
#print axioms TorontoIndependence.independence
#check Sets.Text.toronto_independence
```

## Credits and license

This project was developed with OpenAI Codex. The problem follows
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Toronto.lean#L66).
The argument under GCH is due to W. R. Brian,
[*The Toronto problem*](https://wrbrian.wordpress.com/wp-content/uploads/2012/01/thetorontoproblem.pdf),
Proposition 2.6. The constructibility development is due to Zike Liu.

Released under the [Apache License 2.0](LICENSE).
See [NOTICE](NOTICE) and the [upstream source record](vendor/README.md).
