import TorontoIndependence.Forcing.TCohen
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Boolean completions

Order in P means inclusion of information. Truth values use the usual
Boolean order. Every poset admits the completion obtained from regular
lower sets of its dual. No assumption of separativity is needed here.
-/

open Set Function Heyting OrderDual
namespace TT
universe u v
variable {P : Type u} [PartialOrder P] {B : Type v} [CompleteBooleanAlgebra B]

structure Completion (e : P → B) : Prop where
  positive : ∀ p, e p ≠ ⊥
  stronger : Antitone e
  compatible : ∀ p q, e p ⊓ e q ≠ ⊥ → ∃ r, p ≤ r ∧ q ≤ r
  dense : ∀ b, b ≠ ⊥ → ∃ p, e p ≤ b

namespace Completion

@[instance_reducible]
noncomputable def complete (L : Type u) [Order.Frame L] : CompleteBooleanAlgebra (Regular L) where
  __ := Regular.instBooleanAlgebra
  __ := Regular.gi.liftCompleteLattice

noncomputable def cone (p : P) : Regular (LowerSet Pᵒᵈ) :=
  Regular.toRegular (LowerSet.Iic (toDual p))

theorem canonical (P : Type u) [PartialOrder P] :
    ∃ C : Type u, ∃ _ : CompleteBooleanAlgebra C, ∃ e : P → C, Completion e := by
  let C := Regular (LowerSet Pᵒᵈ)
  let _ : CompleteBooleanAlgebra C := complete _
  refine ⟨C,inferInstance,cone,?_⟩
  have below : ∀ p : P, ∀ b : C,
      cone p ≤ b ↔ toDual p ∈ (b.val : LowerSet Pᵒᵈ) :=
    fun _ _ => (Regular.gi.gc _ _).trans LowerSet.Iic_le
  constructor
  · intro p h
    exact (show toDual p ∉ (⊥ : LowerSet Pᵒᵈ) from notMem_empty _) ((below p ⊥).mp h.le)
  · intro p q pq
    apply Regular.toRegular.monotone
    exact LowerSet.Iic_le.mpr pq
  · intro p q h
    by_contra! no
    apply h
    have s : LowerSet.Iic (toDual p) ⊓ LowerSet.Iic (toDual q) = ⊥ := by
      apply le_bot_iff.mp
      intro r m
      exact (no (ofDual r) m.1 m.2).elim
    apply Regular.coe_injective
    change (LowerSet.Iic (toDual p))ᶜᶜ ⊓ (LowerSet.Iic (toDual q))ᶜᶜ = ⊥
    rw [← compl_compl_inf_distrib,s,compl_bot,compl_top]
  · intro b nonzero
    by_contra! no
    apply nonzero
    apply le_bot_iff.mp
    change (b.val : LowerSet Pᵒᵈ) ≤ ⊥
    intro p m
    exact (no (ofDual p) ((below _ b).mpr m)).elim

variable {e : P → B} {x y : B} {p q : P}

theorem nontrivial [Nonempty P] (h : Completion e) : Nontrivial B := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨e p,⊥,h.positive p⟩

theorem disjoint_iff (x y : B) : x ⊓ yᶜ = ⊥ ↔ x ≤ y := by
  rw [← _root_.disjoint_iff,← le_compl_iff_disjoint_right,compl_compl]

theorem test (h : Completion e) (a : ∀ p, e p ≤ x → e p ≤ y) : x ≤ y := by
  rw [← disjoint_iff]
  by_contra ne
  obtain ⟨p,l⟩ := h.dense _ ne
  exact h.positive p <| le_bot_iff.mp <|
    (le_inf (a p (l.trans inf_le_left)) (l.trans inf_le_right)).trans_eq inf_compl_eq_bot

theorem refines (h : Completion e) (ne : e p ⊓ x ≠ ⊥) :
    ∃ q ≥ p, e q ≤ x := by
  obtain ⟨u,hu⟩ := h.dense _ ne
  have pu := hu.trans inf_le_left
  obtain ⟨q,pq,uq⟩ := h.compatible p u (by rw [inf_eq_right.mpr pu]; exact h.positive _)
  exact ⟨q,pq,(h.stronger uq).trans (hu.trans inf_le_right)⟩

theorem localize (h : Completion e) (a : ∀ q ≥ p, ∃ r ≥ q, e r ≤ x) : e p ≤ x := by
  rw [← disjoint_iff]
  by_contra ne
  obtain ⟨q,pq,b⟩ := h.refines ne
  obtain ⟨r,qr,c⟩ := a q pq
  exact h.positive r <| le_bot_iff.mp <|
    (le_inf c ((h.stronger qr).trans b)).trans_eq inf_compl_eq_bot

theorem join {J : Sort*} {f : J → B} (h : Completion e) :
    e p ≤ ⨆ j, f j ↔ ∀ q ≥ p, ∃ r ≥ q, ∃ j, e r ≤ f j := by
  constructor
  · intro k q pq
    have m : e q ⊓ (⨆ j, f j) ≠ ⊥ := by
      rw [inf_eq_left.mpr ((h.stronger pq).trans k)]
      exact h.positive _
    rw [inf_iSup_eq,ne_eq,iSup_eq_bot] at m
    obtain ⟨j,ne⟩ := not_forall.mp m
    obtain ⟨r,qr,d⟩ := h.refines ne
    exact ⟨r,qr,j,d⟩
  · intro step
    apply h.localize
    intro q pq
    obtain ⟨r,qr,j,k⟩ := step q pq
    exact ⟨r,qr,k.trans (le_iSup f j)⟩

end Completion
end TT
