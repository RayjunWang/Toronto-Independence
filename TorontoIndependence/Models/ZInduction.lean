import TorontoIndependence.Models.ZCollection

/-!
# Foundation and infinity
-/
namespace BV
open Sets
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

namespace Name
variable {p : B} {x y z : Name B}

theorem inductionB {f : Name B → B} (F : Cong f)
    (step : ∀ x, ball x f ≤ f x) (x : Name B) (p : B) : p ≤ f x := by
  induction x generalizing p with
  | mk I w s ih =>
    apply le_trans _ (step _)
    exact ballChildren F (fun i q _ _ => ih i q)

@[simp] theorem self_mem (x : Name B) : mem x x = ⊥ := by
  have h : ⊤ ≤ (mem x x)ᶜ := by
    apply inductionB (Cong.mem .id .id).neg
    intro t
    apply negI
    intro p l m
    exact clash m (ballE (f := fun z => (mem z z)ᶜ) l m)
  exact le_bot_iff.mp (clash le_rfl (le_top.trans h))

def disj (a y : Name B) := ball a (fun z => (mem z y)ᶜ)

theorem disj_cong (a : Name B) : Cong (disj a) :=
  Cong.ball (.const a) (fun z => (Cong.mem (.const z) .id).neg)

theorem foundation (a t : Name B) : mem t a ≤ bex a (disj a) := by
  let v := bex a (disj a)
  let f := fun x => mem x a ⇨ v
  have S : ∀ x, ball x f ≤ f x := by
    intro x
    apply impI
    intro p l m
    apply byParts v (fun _ _ k => k)
    intro q r no
    apply bexI x (r.trans m)
    apply ballI
    intro z b c ma
    apply negI
    intro w d mx
    have h : w ≤ f z := ballE (f := f) ((d.trans c).trans (r.trans l)) mx
    exact clash (mp h (d.trans ma)) ((d.trans c).trans no)
  have h := inductionB (f := f) ((Cong.mem .id (.const a)).imp (.const v)) S t (mem t a)
  exact mp h le_rfl

def suc (x : Name B) : Name B :=
  mk (Option x.idx) (fun i => Option.elim i ⊤ x.wt)
    (fun i => Option.elim i x x.sub)

theorem mem_suc (t x : Name B) : mem t (suc x) = mem t x ⊔ equal t x := by
  apply le_antisymm
  · apply memE le_rfl
    rintro (_|i) p _ w e
    · exact e.trans le_sup_right
    · exact (memI (y := x) i w e).trans le_sup_left
  · apply sup_le
    · apply memE le_rfl
      intro i p _ w e
      exact memI (y := suc x) (some i) w e
    · exact memI (y := suc x) none le_top le_rfl

theorem to_suc (e : p ≤ equal x y) (h : p ≤ mem z (suc x)) :
    p ≤ mem z (suc y) := by
  rw [mem_suc] at h ⊢
  exact casesOr h (fun _ l a => (transport (l.trans e) a).trans le_sup_left)
    (fun _ l a => (chain a (l.trans e)).trans le_sup_right)

theorem suc_respects : Respects (@suc B _) := by
  intro x y p e
  exact ext (fun _ _ l => to_suc (l.trans e)) (fun _ _ l => to_suc (sym (l.trans e)))

def numeral : ℕ → Name B
  | 0 => empty
  | n+1 => suc (numeral n)

def omega : Name B := mk (ULift.{u} ℕ) (fun _ => ⊤) (fun i => numeral i.down)

theorem to_omega (n : ℕ) (p : B) : p ≤ mem (numeral n) omega :=
  memI (y := omega) (ULift.up n) le_top (eqR _ _)

theorem omega_step (h : p ≤ mem x omega) : p ≤ mem (suc x) omega := by
  apply memE h
  rintro ⟨n⟩ q _ _ e
  exact move (sym (suc_respects e)) (to_omega (n+1) q)

end Name

open Name
namespace Ultra
variable (U : Ultra B)

theorem regularity (a : U.World) (h : ∃ z, z ∈ a) :
    ∃ y, y ∈ a ∧ ∀ z, z ∈ a → z ∉ y := by
  obtain ⟨s,rfl⟩ := U.rep a
  obtain ⟨z,m⟩ := h
  obtain ⟨t,rfl⟩ := U.rep z
  have good := U.up (foundation s t) (U.belongs.mp m)
  obtain ⟨y,k,d⟩ := (U.bex_iff (disj_cong s)).mp good
  refine ⟨_,k,?_⟩
  intro z hz
  obtain ⟨u,rfl⟩ := U.rep z
  exact U.neg.mp ((U.ball_iff (Cong.mem .id (.const y)).neg).mp d u hz)

theorem infinity :
    ∃ t : U.World, (∃ e, e ∈ t ∧ Sets.IsEmpty e) ∧ ∀ x, x ∈ t → ∃ y, y ∈ t ∧ Successor x y := by
  refine ⟨U.read omega,⟨U.read empty,U.of_top (to_omega 0 _),U.empty_world⟩,?_⟩
  intro x h
  obtain ⟨a,rfl⟩ := U.rep x
  refine ⟨U.read (suc a),U.up (omega_step le_rfl) (U.belongs.mp h),?_⟩
  intro z
  obtain ⟨b,rfl⟩ := U.rep z
  rw [U.belongs,mem_suc,U.sup,U.belongs,U.eq]

end Ultra
end
end BV
