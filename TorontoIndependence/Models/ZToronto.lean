import TorontoIndependence.Models.ZContinuity

/-!
# A model of ZFC with a nondiscrete Hausdorff Toronto space

The metatheory here is Lean with its universes. No generic filter
over the entire universe, axiom about the continuum, or assumption
of a model of set theory occurs in the final statement.
-/
namespace BV.Space
open Name TorontoRanks TT Sets
noncomputable section
variable {B J : Type 1} [CompleteBooleanAlgebra B]
variable {M : Rk → J → B} {H : Rk → Rk → B} {y : Name B}

theorem forward (P : BooleanCopy M (weights y) H) :
    Columns M (edge (graphName H)) := by
  intro i
  obtain ⟨j,k⟩ := P.forward i
  exact ⟨j,fun a b => (graph_at a b).le.trans (k a b)⟩

theorem backward (P : BooleanCopy M (weights y) H) :
    Columns M (fun x z => edge (graphName H) z x) := by
  intro i
  obtain ⟨j,k⟩ := P.backward i
  exact ⟨j,fun a b => (graph_at b a).le.trans (k b a)⟩

theorem toronto (U : Ultra B) (safe : PreservesFirstUncountable B) (s : BooleanPattern M)
    {T : U.World} (t : Generates (U.read X) (U.read (base M)) T) :
    Sets.TorontoSpace (U.read X) T := by
  intro Y sub size
  obtain ⟨w,rfl⟩ := U.rep Y
  have big := large U safe sub size
  obtain ⟨G,P⟩ := s.copies (weights w)
  let g := graphName G
  have idX : IsSub (U.read X) (U.read X) := fun _ m => m
  exact ⟨U.read g,U.homeo (basis U M) t (bijective U P sub big)
    (local_read U (U.edge_repr g) (forward P) idX sub)
    (local_read U (U.edge_flip g) (backward P) sub idX)⟩

theorem example_in_quotient (U : Ultra B) (safe : PreservesFirstUncountable B)
    (s : BooleanPattern M) :
    ∃ T, Sets.Topology (U.read X) T ∧ Hausdorff (U.read X) T ∧
      Sets.TorontoSpace (U.read X) T ∧ ¬ Discrete (U.read X) T := by
  obtain ⟨T,t⟩ := U.exists_generated (U.read X) (U.read (base M))
  have b := basis U M
  exact ⟨T,U.topology b t,t.t2 b (t2 U s),toronto U safe s t,
    t.nondiscrete U.zfc (U.of_top (point _ _)) (limit U s)⟩

/-- Every ultrafilter on this algebra gives a countermodel. -/
theorem refutes (U : Ultra B) (safe : PreservesFirstUncountable B) (s : BooleanPattern M) :
    Sets.ZFC U.World ∧ ¬ Sets.Assertion U.World := by
  obtain ⟨T,t,h,c,n⟩ := example_in_quotient U safe s
  exact ⟨U.zfc,fun a => n (a _ T t h c)⟩

end
end BV.Space

namespace Sets

/-- An ordinary model with equality and one binary relation.
All quantifiers in the Toronto assertion range over that domain. -/
theorem toronto_countermodel :
    ∃ M : Type 2, ∃ _ : Membership M M, ZFC M ∧ ¬ Assertion M := by
  obtain ⟨B,str,_,nontriv,safe,J,m,h⟩ := TT.boolean_counterexample
  obtain ⟨U⟩ := BV.Ultra.exists_ultra B
  exact ⟨U.World,inferInstance,BV.Space.refutes U safe h⟩

end Sets
