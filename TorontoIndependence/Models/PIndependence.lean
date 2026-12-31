import TorontoIndependence.Models.PDiagonal

/-!
# The Toronto problem is independent of ZFC

The theorem uses Mathlib's semantic consequence relation. Both models
are constructed in Lean's metatheory. No hypothesis about GCH in the
ambient universe is needed.
-/
open FirstOrder Language

namespace Sets

theorem toronto_positive_model :
    ∃ M : Type 2, ∃ _ : Membership M M, ZFC M ∧ Assertion M :=
  ⟨Inner.K,inferInstance,Inner.zfc,Inner.affirmative⟩

theorem toronto_models :
    (∃ M : Type 2, ∃ _ : Membership M M, ZFC M ∧ Assertion M) ∧
    (∃ M : Type 2, ∃ _ : Membership M M, ZFC M ∧ ¬ Assertion M) :=
  ⟨toronto_positive_model,toronto_countermodel⟩

namespace Text

theorem positive : (theory ∪ {problem}).IsSatisfiable := of_true Inner.zfc Inner.affirmative

theorem both_consistent :
    (theory ∪ {problem}).IsSatisfiable ∧ (theory ∪ {problem.not}).IsSatisfiable :=
  ⟨positive,negative⟩

theorem independence : ¬ (theory ⊨ᵇ problem) ∧ ¬ (theory ⊨ᵇ problem.not) :=
  ⟨not_entailed,other_direction positive⟩

universe u

/-- The membership sentence expresses exactly the indicated topological
statement in every full small-set universe. In the pure membership
language neither that sentence nor its negation follows from ZFC. -/
theorem toronto_independence :
    (ZFSet.{u} ⊨ problem ↔
      ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [Toronto.TorontoSpace X],
        DiscreteTopology X) ∧
    (∀ (M : Type u) [Membership M M], M ⊨ theory ↔ ZFC M) ∧
    ¬ (theory ⊨ᵇ problem) ∧ ¬ (theory ⊨ᵇ problem.not) :=
  ⟨meaning,fun M _ => exact_theory M,independence⟩

end Text
end Sets
