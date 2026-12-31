import TorontoIndependence.Forcing.TBoolean

/-!
# Truth values of observations on conditions

The value of an event is the join of its witnessing conditions. A
condition lies below the value exactly when witnesses are dense above
it, provided the witnesses are persistent.
-/
open Set Function TorontoRanks
namespace TT
universe u v
variable {I : Type 1} {B : Type u} [CompleteBooleanAlgebra B] {e : Q I → B}

def event (e : Q I → B) (D : Q I → Prop) : B := ⨆ p : {p // D p}, e p.val
def coin (x y : B) := (x ⊓ y) ⊔ (xᶜ ⊓ yᶜ)
def truth (e : Q I → B) (f : Q I → Bool) := event e fun p => Holds p f true
def column (e : Q I → B) (F : Set (Test I)) (a : Rk) (i : F) :=
  truth e (fun p => i.val p (Pt.root a))
def graph (e : Q I → B) (g : Move I) (a b : Rk) :=
  event e fun p => Holds p (fun q => g q (Pt.root a)) (Pt.root b)

namespace Completion
variable {x y : B} {p : Q I}

theorem event_of {D : Q I → Prop} (h : D p) : e p ≤ event e D :=
  le_iSup (fun q : {q // D q} => e q.val) ⟨p,h⟩

theorem refine_event {D : Q I → Prop} (h : Completion e)
    (up : ∀ p q, p ≤ q → D p → D q) (a : e p ≤ event e D) :
    ∀ q ≥ p, ∃ r ≥ q, D r := by
  intro q pq
  obtain ⟨r,qr,⟨s,m⟩,le⟩ := h.join.mp a q pq
  change e r ≤ e s at le
  obtain ⟨u,ru,su⟩ := h.compatible r s
    (by rw [inf_eq_left.mpr le]; exact h.positive _)
  exact ⟨u,qr.trans ru,up _ _ su m⟩

theorem refine_hold {A : Type v} {f : Q I → A} {a : A} (h : Completion e)
    (k : e p ≤ event e (fun q => Holds q f a)) :
    ∀ q ≥ p, ∃ r ≥ q, Holds r f a :=
  h.refine_event (fun _ _ pq (t : Holds _ f a) => t.mono pq) k

theorem refine_graph {g : Move I} {a b : Rk} (h : Completion e) (k : e p ≤ graph e g a b) :
    ∀ q ≥ p, ∃ r ≥ q, Holds r (fun s => g s (Pt.root a)) (Pt.root b) :=
  h.refine_hold k

theorem false_bit (h : Completion e) {f : Q I → Bool} (no : Holds p f false) :
    e p ≤ (truth e f)ᶜ := by
  rw [le_compl_iff_disjoint_right,_root_.disjoint_iff]
  by_contra ne
  obtain ⟨q,pq,yes⟩ := h.refines ne
  obtain ⟨r,qr,ok⟩ := h.refine_hold (f := f) (a := true) yes q le_rfl
  have bad := (no r (pq.trans qr)).symm.trans ok.now
  cases bad

theorem true_bit {f : Q I → Bool} (yes : Holds p f true) : e p ≤ truth e f :=
  event_of (D := fun q => Holds q f true) yes

theorem same (h : Completion e) {f g : Q I → Bool} (s : Settles f)
    (eq : Above p (fun q => f q = g q)) : e p ≤ coin (truth e f) (truth e g) := by
  apply h.localize
  intro q pq
  obtain ⟨r,qr,k⟩ := s q
  have a : Holds r f (f r) := k
  have b : Holds r g (f r) := fun l rl => (eq l (pq.trans (qr.trans rl))).symm.trans (k l rl)
  refine ⟨r,qr,?_⟩
  cases v : f r
  · rw [v] at a b
    exact le_sup_of_le_right (le_inf (h.false_bit a) (h.false_bit b))
  · rw [v] at a b
    exact le_sup_of_le_left (le_inf (true_bit a) (true_bit b))

theorem different (h : Completion e) {f g : Q I → Bool} (s : Settles f)
    (ne : Above p (fun q => f q ≠ g q)) : e p ≤ (coin (truth e f) (truth e g))ᶜ := by
  apply h.localize
  intro q pq
  obtain ⟨r,qr,k⟩ := s q
  have a : Holds r f (f r) := k
  have b : Holds r g (!f r) := by
    intro l rl
    have bad : f l ≠ g l := ne l (pq.trans (qr.trans rl))
    rw [k l rl] at bad
    cases he : f r <;> cases hj : g l <;> first | rfl | exact (bad (he.trans hj.symm)).elim
  refine ⟨r,qr,?_⟩
  rw [coin,compl_sup,compl_inf,compl_inf,compl_compl,compl_compl]
  cases v : f r
  · rw [v] at a b
    exact le_inf (le_sup_of_le_left (h.false_bit a)) (le_sup_of_le_right (true_bit b))
  · rw [v] at a b
    exact le_inf (le_sup_of_le_right (h.false_bit b)) (le_sup_of_le_left (true_bit a))

theorem both_graph (h : Completion e) {g : Move I} {a b c d : Rk}
    (ne : graph e g a b ⊓ graph e g c d ≠ ⊥) : (a = c ↔ b = d) := by
  obtain ⟨p,k⟩ := h.dense _ ne
  obtain ⟨q,pq,v⟩ := h.refine_graph (k.trans inf_le_left) p le_rfl
  obtain ⟨r,qr,w⟩ := h.refine_graph (k.trans inf_le_right) q pq
  have eq : g r (Pt.root a) = Pt.root b := v r qr
  have eq' := w.now
  constructor
  · rintro rfl
    exact Pt.root_inj (eq.symm.trans eq')
  · rintro rfl
    exact Pt.root_inj ((g r).injective (eq.trans eq'.symm))

end Completion
end TT
