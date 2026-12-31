import TorontoIndependence.Forcing.TTwoValues

/-!
# Transfer of a completion along an isomorphism of dense suborders
-/
open Set Function
namespace TT.Completion
universe u v
variable {P R : Type u} [PartialOrder P] [PartialOrder R]
variable {B : Type v} [CompleteBooleanAlgebra B] {e : P → B}

theorem extract {J : Sort*} {f : J → B} {b : B} (ne : (⨆ j, f j) ⊓ b ≠ ⊥) :
    ∃ j, f j ⊓ b ≠ ⊥ := by
  rw [iSup_inf_eq,ne_eq,iSup_eq_bot] at ne
  exact not_forall.mp ne

theorem transfer (h : Completion e) (iso : Tree.DenseIso P R) :
    ∃ d : R → B, Completion d := by
  obtain ⟨A,C,da,dc,⟨f⟩⟩ := iso
  let d : R → B := fun r => ⨆ a : {a : A // r ≤ (f a).val}, e a.val.val
  have low : ∀ r, ∀ a : A, r ≤ (f a).val → e a.val ≤ d r :=
    fun r a hr => le_iSup (fun b : {a : A // r ≤ (f a).val} => e b.val.val) ⟨a,hr⟩
  have eq : ∀ a : A, d (f a).val = e a.val := by
    intro a
    refine le_antisymm (iSup_le fun b => ?_) (low _ a le_rfl)
    exact h.stronger (show a ≤ b.val from (f.le_iff_le).mp b.property)
  refine ⟨d,?_⟩
  constructor
  · intro r zero
    obtain ⟨c,m,l⟩ := dc r
    obtain ⟨a,ea⟩ := f.surjective ⟨c,m⟩
    have b : r ≤ (f a).val := by rw [ea]; exact l
    exact h.positive _ (le_bot_iff.mp ((low r a b).trans_eq zero))
  · intro r s rs
    exact iSup_le fun a => low r a.val (rs.trans a.property)
  · intro r s ne
    unfold d at ne
    obtain ⟨a,k⟩ := extract ne
    rw [inf_comm] at k
    obtain ⟨b,m⟩ := extract k
    obtain ⟨p,bp,ap⟩ := h.compatible _ _ m
    obtain ⟨q,hq,pq⟩ := da p
    let c : A := ⟨q,hq⟩
    exact ⟨(f c).val,a.property.trans (show f a.val ≤ f c from f.monotone (ap.trans pq)),
      b.property.trans (show f b.val ≤ f c from f.monotone (bp.trans pq))⟩
  · intro b nonzero
    obtain ⟨p,l⟩ := h.dense b nonzero
    obtain ⟨q,m,pq⟩ := da p
    exact ⟨(f ⟨q,m⟩).val,(eq ⟨q,m⟩).le.trans ((h.stronger pq).trans l)⟩

theorem dense_symm (h : Tree.DenseIso P R) : Tree.DenseIso R P := by
  obtain ⟨A,C,da,dc,⟨f⟩⟩ := h
  exact ⟨C,A,dc,da,⟨f.symm⟩⟩

end TT.Completion
