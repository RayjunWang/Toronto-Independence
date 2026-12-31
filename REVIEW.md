# How to check the Toronto independence theorem

The quickest way to review the result is to check the sentence, then the
two models, then the non-entailments. The links below follow those steps
even though the files compile in dependency order.

## 1. Identify the question

For any topological space $X$, [`IsToronto X`](TorontoIndependence/Statement/Topology.lean)
means that every subset $Y$ of the same cardinality, with the induced
topology, is homeomorphic to $X$. This formulation uses
`Nonempty (↥Y ≃ₜ X)`. The equivalent [`Toronto.TorontoSpace` class](TorontoIndependence/Topology/TorontoGCH.lean)
supplies the homeomorphisms. [`TopologyChecks`](TorontoIndependence/TopologyChecks.lean)
passes between these formulations using classical choice.

Let $E$ assert the existence of a **nondiscrete Hausdorff** Toronto space,
and let $D$ assert that all Hausdorff Toronto spaces are discrete.

| Expression | Meaning |
| --- | --- |
| [`TorontoIndependence.existence`](TorontoIndependence/Statement/Sentence.lean) | $E$ as a closed formula with membership and equality |
| [`Sets.Assertion M`](TorontoIndependence/Models/ZTarget.lean) | $D$ spelled out using membership in a structure $M$ |
| [`Sets.Text.problem`](TorontoIndependence/Models/ZSentence.lean) | $D$ in the project's own membership language |
| [`Crosscheck.problem`](TorontoIndependence/Models/PExternal.lean) | $D$ translated to the language used by the constructibility library |

[`Code.interpretation`](TorontoIndependence/Statement/ReadSentence.lean)
proves $M\models E$ exactly when `¬ Sets.Assertion M` for **any**
membership structure. The formulas use internal sets for subsets, open sets
and graphs of functions. The homeomorphism clauses use traces of ambient
opens on the subspace in both directions.

[`Sets.alignment`](TorontoIndependence/Models/ZAlignment.lean) establishes
the ordinary mathematical meaning of $D$ in `ZFSet.{u}`.
[`existence_iff`](TorontoIndependence/TopologyChecks.lean) then identifies
$E$ there with the usual existence statement in `Type u`. In another model,
the same formula ranges over that model's sets. Its cardinalities and
family of subsets can differ from those in the ambient universe.

## 2. Follow the model with no example

For orientation, [`cardinal_obstruction`](TorontoIndependence/TopologyChecks.lean)
shows that the isolated points of a nondiscrete example form an infinite
dense set $I$ with $|I|<|X|$ and $2^{|I|}=2^{|X|}$. All full-sized
subspaces containing $I$ have exactly those isolated points. Their
homeomorphisms from $X$ are determined by restrictions to $I$ because
the codomain is Hausdorff. Counting those traces gives the obstruction.
[`discrete_of_gch`](TorontoIndependence/TopologyChecks.lean) excludes this
equality under GCH.

The model proof works inside the constructible universe $L$.

1. [`PBridge`](TorontoIndependence/Models/PBridge.lean) interprets membership
   on the constructible carrier. [`PSize`](TorontoIndependence/Models/PSize.lean)
   and [`PGraphs`](TorontoIndependence/Models/PGraphs.lean) give internal
   size bounds for the codes of traces.
2. [`PIsolated`](TorontoIndependence/Models/PIsolated.lean) and
   [`PTrace`](TorontoIndependence/Models/PTrace.lean) show why a trace on the
   isolated points determines the target. [`PParallel`](TorontoIndependence/Models/PParallel.lean)
   supplies two disjoint copies away from those points.
3. [`PDiagonal`](TorontoIndependence/Models/PDiagonal.lean) keeps one copy to
   preserve size. On the other, it disagrees with the range of every
   possible trace at the point assigned to that trace. The definition uses
   separation inside $L$. This proves `Inner.affirmative`.

## 3. Follow the model with an example

The countermodel uses Boolean values to handle the subsets that appear in
the new model. Three passages are particularly useful to inspect.

1. **From finite conditions to the matrix.** Read the specification
   [`BooleanPattern`](TorontoIndependence/Forcing/TMatrix.lean) first.
   A column supplies a binary test on the countable ordinals.
   [`TSchedule`](TorontoIndependence/Forcing/TSchedule.lean) normalizes
   the names, [`TCertificate`](TorontoIndependence/Forcing/TCertificate.lean)
   assembles the stages, and [`TBoolNames`](TorontoIndependence/Forcing/TBoolNames.lean)
   treats arbitrary Boolean-valued predicates on the rows.
   [`TT.boolean_counterexample`](TorontoIndependence/Forcing/TTruth.lean)
   constructs a nontrivial complete Boolean algebra and a matrix, with no
   extra hypotheses.
2. **From Boolean truth to an ordinary model.**
   [`ZMix`](TorontoIndependence/Models/ZMix.lean) supplies a name attaining
   an existential Boolean value. [`ZUltra`](TorontoIndependence/Models/ZUltra.lean)
   forms the quotient by an ultrafilter, and
   [`ZSemantics`](TorontoIndependence/Models/ZSemantics.lean) proves the
   truth lemma. The proof of the ZFC axioms culminates in
   [`BV.Ultra.zfc`](TorontoIndependence/Models/ZChoice.lean). External
   well-foundedness of the quotient is unnecessary.
3. **From full size to a homeomorphism.**
   [`ZHigh`](TorontoIndependence/Models/ZHigh.lean) uses the Boolean value
   of the entire injection assertion to get the required unboundedness.
   This avoids assuming countable completeness of the ultrafilter.
   [`ZBasis`](TorontoIndependence/Models/ZBasis.lean),
   [`ZSeparate`](TorontoIndependence/Models/ZSeparate.lean) and
   [`ZContinuity`](TorontoIndependence/Models/ZContinuity.lean) verify
   the topology and maps internally.
   [`Sets.toronto_countermodel`](TorontoIndependence/Models/ZToronto.lean)
   combines the construction with the interpretation of $D$.

## 4. Check the conclusion

[`ModelChecks`](TorontoIndependence/ModelChecks.lean) proves satisfiability
of both $\mathrm{ZFC}\cup\{E\}$ and $\mathrm{ZFC}\cup\{\neg E\}$,
using [`Theory.ZFC`](vendor/ConstructibleUniverse/ModelTheory/SetTheory/ZFC.lean).
Each model rules out one semantic consequence. Separately,
[`Sets.Text.toronto_independence`](TorontoIndependence/Models/PIndependence.lean)
bundles the interpretation of $D$, the characterization of the project's
first-order theory, and both non-entailments.
[`PRename`](TorontoIndependence/Models/PRename.lean) and
[`PExternal`](TorontoIndependence/Models/PExternal.lean) check $D$ against
the other specification of ZFC.

Lean checks these statements in its own metatheory. The [Left to Solve
brief](https://lefttosolve.com/p/Toronto.DiscreteTopology.of_t2_of_torontoSpace/agent.txt)
requests either an unconditional proof of discreteness or its negation in
the ambient universe. The pair of non-entailments has a different type.
The [submission](https://github.com/lefttosolve2/open-math-agents/issues/418475) explains the usual relative consistency
argument using forcing.
