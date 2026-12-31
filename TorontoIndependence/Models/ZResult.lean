import TorontoIndependence.Models.ZFirstOrder
import TorontoIndependence.Models.ZStandard
import Mathlib.ModelTheory.Satisfiability

/-!
# Logical consequence in Mathlib

The negative model is unconditional in Lean. The positive standard
interpretation here has the indicated meta-level GCH assumption.
-/
namespace Sets.Text
open FirstOrder Language Cardinal
universe u

theorem meaning : ZFSet.{u} ⊨ problem ↔
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [Toronto.TorontoSpace X],
      DiscreteTopology X :=
  (problem_read _).trans alignment

theorem of_true {M : Type*} [Membership M M] (z : ZFC M) (p : Assertion M) :
    (theory ∪ {problem}).IsSatisfiable := by
  have : Nonempty M := z.inhabited
  have : M ⊨ theory ∪ {problem} := Theory.model_union_iff.mpr
    ⟨(exact_theory M).mpr z,Theory.model_singleton_iff.mpr ((problem_read M).mpr p)⟩
  exact Theory.Model.isSatisfiable M

theorem of_false {M : Type*} [Membership M M] (z : ZFC M) (p : ¬ Assertion M) :
    (theory ∪ {problem.not}).IsSatisfiable := by
  have : Nonempty M := z.inhabited
  have : M ⊨ theory ∪ {problem.not} := Theory.model_union_iff.mpr
    ⟨(exact_theory M).mpr z,Theory.model_singleton_iff.mpr
      ((Sentence.realize_not M).mpr (mt (problem_read M).mp p))⟩
  exact Theory.Model.isSatisfiable M

theorem negative : (theory ∪ {problem.not}).IsSatisfiable := by
  obtain ⟨M,r,z,n⟩ := toronto_countermodel
  exact of_false z n

theorem not_entailed : ¬ (theory ⊨ᵇ problem) :=
  fun h => (Theory.models_iff_not_satisfiable problem).mp h negative

theorem positive_of_gch (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) :
    (theory ∪ {problem}).IsSatisfiable := by
  obtain ⟨z,p⟩ := standard_positive gch
  exact of_true z p

theorem other_direction (yes : (theory ∪ {problem}).IsSatisfiable) :
    ¬ (theory ⊨ᵇ problem.not) := by
  obtain ⟨M⟩ := yes
  have h : M ⊨ theory ∪ {problem} := inferInstance
  obtain ⟨a,b⟩ := Theory.model_union_iff.mp h
  intro k
  exact (Sentence.realize_not M).mp (k.realize_sentence M) (Theory.model_singleton_iff.mp b)

theorem independent_under_meta_gch (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) :
    ¬ (theory ⊨ᵇ problem) ∧ ¬ (theory ⊨ᵇ problem.not) :=
  ⟨not_entailed,other_direction (positive_of_gch gch)⟩

end Sets.Text
