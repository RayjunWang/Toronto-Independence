import TorontoIndependence.Models.PRename

/-!
# Independence with the constructibility library's ZFC

In particular, this version uses that library's disjoint-family
axiom of choice and its finite-parameter replacement scheme. On the
positive side it uses its own ZFC theorem directly.
-/
namespace Crosscheck
open FirstOrder Language Sets
noncomputable section

variable {M : Type*} [Membership M M]
attribute [local instance] meaning forward

open Sets.Text in
theorem choice (h : Sets.ZFC M) : FirstOrder.SetTheory.ModelsChoice M := by
  intro a nonemp disjoint
  obtain ⟨g,_,c⟩ := h.choice a nonemp
  obtain ⟨b,w⟩ := h.union a
  let phi : Text.Pred :=
    ex fun l x => belongs x (l (some 0)) ⊓ (belongs (l none) x ⊓ edge (l (some 1)) x (l none))
  let v : ℕ → M := fun i => if i = 0 then a else g
  obtain ⟨s,t⟩ := h.separation phi v b
  have iff : ∀ z : M, z ∈ s ↔ z ∈ b ∧ ∃ x, x ∈ a ∧ z ∈ x ∧ Edge g x z := by
    intro z
    rw [t]
    simp [unary,phi,v]
  refine ⟨s,?_⟩
  intro x m
  obtain ⟨y,n,e,k⟩ := c x m
  have ys := (iff y).mpr ⟨(w _).mpr ⟨_,m,n⟩,x,m,n,e⟩
  refine ⟨y,n,ys,?_⟩
  intro z r u
  obtain ⟨_,d,j,i,p⟩ := (iff z).mp u
  have l : x = d := by
    by_contra ne
    exact disjoint x m d j ne z r i
  subst d
  exact k z p

theorem zfc (h : Sets.ZFC M) : M ⊨ Theory.ZFC :=
  Theory.model_ZFC_iff.mpr ⟨zf h,choice h⟩

def problem : Language.setTheory.Sentence := Inner.bridge.onSentence Sets.Text.problem

theorem read (M : Type*) [Membership M M] : M ⊨ problem ↔ Sets.Assertion M :=
  (Inner.bridge.realize_onSentence M _).trans (Sets.Text.problem_read _)

universe u

theorem original : ZFSet.{u} ⊨ problem ↔
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [Toronto.TorontoSpace X],
      DiscreteTopology X :=
  (read _).trans Sets.alignment

theorem yes : (Theory.ZFC ∪ {problem}).IsSatisfiable := by
  have : Nonempty Inner.K := Inner.zfc.inhabited
  have a : Inner.K ⊨ Theory.ZFC := Constructible.Model.lCarrier_models_ZFC
  have : Inner.K ⊨ Theory.ZFC ∪ {problem} := Theory.model_union_iff.mpr
    ⟨a,Theory.model_singleton_iff.mpr ((read _).mpr Inner.affirmative)⟩
  exact Theory.Model.isSatisfiable Inner.K

theorem no : (Theory.ZFC ∪ {problem.not}).IsSatisfiable := by
  obtain ⟨D,r,k,f⟩ := Sets.toronto_countermodel
  have : Nonempty D := k.inhabited
  have : D ⊨ Theory.ZFC ∪ {problem.not} := Theory.model_union_iff.mpr
    ⟨zfc k,Theory.model_singleton_iff.mpr ((Sentence.realize_not _).mpr (mt (read D).mp f))⟩
  exact Theory.Model.isSatisfiable D

theorem independence :
    ¬ (Theory.ZFC ⊨ᵇ problem) ∧ ¬ (Theory.ZFC ⊨ᵇ problem.not) := by
  refine ⟨fun k => (Theory.models_iff_not_satisfiable problem).mp k no,?_⟩
  obtain ⟨D⟩ := yes
  have h : D ⊨ Theory.ZFC ∪ {problem} := inferInstance
  obtain ⟨a,b⟩ := Theory.model_union_iff.mp h
  intro k
  exact (Sentence.realize_not D).mp (k.realize_sentence D) (Theory.model_singleton_iff.mp b)

end
end Crosscheck
