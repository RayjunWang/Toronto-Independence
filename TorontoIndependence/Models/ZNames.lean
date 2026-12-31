import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn

/-!
# Names over a complete Boolean algebra

Universe u bounds the size of each list of direct children. The full
universe of names lives in u+1. No ranking assumption on the algebra or
cardinal arithmetic is needed for the interpretation.
-/

namespace BV
universe u v
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]
variable {p q a b : B}

theorem casesJoin {ι : Sort v} {f : ι → B} (h : p ≤ ⨆ i, f i)
    (k : ∀ i, ∀ q ≤ p, q ≤ f i → q ≤ b) : p ≤ b := by
  have t := inf_eq_left.mpr h
  rw [inf_iSup_eq] at t
  exact t.symm.le.trans (iSup_le fun i => k i _ inf_le_left inf_le_right)

theorem casesOr (h : p ≤ a ⊔ b) (k : ∀ q ≤ p, q ≤ a → q ≤ c)
    (l : ∀ q ≤ p, q ≤ b → q ≤ c) : p ≤ c := by
  have t := inf_eq_left.mpr h
  rw [inf_sup_left] at t
  exact t.symm.le.trans (sup_le (k _ inf_le_left inf_le_right) (l _ inf_le_left inf_le_right))

theorem byParts (a : B) (k : ∀ q ≤ p, q ≤ a → q ≤ b)
    (l : ∀ q ≤ p, q ≤ aᶜ → q ≤ b) : p ≤ b :=
  casesOr (le_top.trans_eq sup_compl_eq_top.symm) k l

theorem clash (h : p ≤ a) (n : p ≤ aᶜ) : p ≤ b :=
  (le_inf h n).trans (inf_compl_eq_bot.le.trans bot_le)

theorem negI (h : ∀ q ≤ p, q ≤ a → q ≤ ⊥) : p ≤ aᶜ :=
  le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr (h _ inf_le_left inf_le_right))

theorem impI (h : ∀ q ≤ p, q ≤ a → q ≤ b) : p ≤ a ⇨ b :=
  le_himp_iff.mpr (h _ inf_le_left inf_le_right)

theorem mp (h : p ≤ a ⇨ b) (ha : p ≤ a) : p ≤ b :=
  (le_inf le_rfl ha).trans (le_himp_iff.mp h)

theorem dense (h : ∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ r ≤ b) : p ≤ b := by
  apply byParts b (fun _ _ t => t)
  intro q l no
  by_cases z : q = ⊥
  · exact z.le.trans bot_le
  obtain ⟨r,rq,rp,rb⟩ := h q l z
  exact False.elim (rp (le_bot_iff.mp (clash rb (rq.trans no))))

theorem piece {ι : Sort v} {f : ι → B} (h : p ≤ ⨆ i, f i) (nz : p ≠ ⊥) :
    ∃ i, ∃ q ≤ p, q ≠ ⊥ ∧ q ≤ f i := by
  by_contra no
  apply nz
  apply le_bot_iff.mp
  apply casesJoin h
  intro i q l t
  by_contra bad
  exact no ⟨i,q,l,fun e => bad e.le,t⟩

inductive Name (B : Type u) : Type (u+1)
  | mk (I : Type u) (w : I → B) (s : I → Name B)

namespace Name

def idx : Name B → Type u
  | mk I _ _ => I

def wt : (x : Name B) → x.idx → B
  | mk _ w _ => w

def sub : (x : Name B) → x.idx → Name B
  | mk _ _ s => s

omit [CompleteBooleanAlgebra B] in
@[simp] theorem rebuild (x : Name B) : mk x.idx x.wt x.sub = x := by cases x; rfl

def equal : Name B → Name B → B
  | mk I w s, y =>
    (⨅ i : I, w i ⇨ ⨆ j : y.idx, y.wt j ⊓ equal (s i) (y.sub j)) ⊓
    (⨅ j : y.idx, y.wt j ⇨ ⨆ i : I, w i ⊓ equal (s i) (y.sub j))

def mem (x y : Name B) := ⨆ i : y.idx, y.wt i ⊓ equal x (y.sub i)

theorem unfold_equal (x y : Name B) : equal x y =
    (⨅ i, x.wt i ⇨ mem (x.sub i) y) ⊓
    (⨅ j, y.wt j ⇨ ⨆ i, x.wt i ⊓ equal (x.sub i) (y.sub j)) := by
  cases x
  rfl


variable {x y z t : Name B}

theorem equal_symm (x y : Name B) : equal x y = equal y x := by
  induction x generalizing y with
  | mk I w s ih =>
    rw [unfold_equal,unfold_equal y,inf_comm]
    unfold mem
    change ((⨅ j, y.wt j ⇨ ⨆ i, w i ⊓ equal (s i) (y.sub j)) ⊓
      (⨅ i, w i ⇨ ⨆ j, y.wt j ⊓ equal (s i) (y.sub j))) = _
    simp_rw [ih]
    rfl

theorem sides (x y : Name B) : equal x y =
    (⨅ i, x.wt i ⇨ mem (x.sub i) y) ⊓ (⨅ j, y.wt j ⇨ mem (y.sub j) x) := by
  rw [unfold_equal]
  congr 1
  unfold mem
  simp_rw [fun i j => equal_symm (x.sub i) (y.sub j)]

theorem left (h : p ≤ equal x y) (i : x.idx) (hi : p ≤ x.wt i) :
    p ≤ mem (x.sub i) y := by
  rw [sides] at h
  exact mp (h.trans (inf_le_left.trans (iInf_le _ i))) hi

theorem sym (h : p ≤ equal x y) : p ≤ equal y x := h.trans_eq (equal_symm x y)

theorem eqI
    (l : ∀ i, ∀ q ≤ p, q ≤ x.wt i → q ≤ mem (x.sub i) y)
    (r : ∀ j, ∀ q ≤ p, q ≤ y.wt j → q ≤ mem (y.sub j) x) :
    p ≤ equal x y := by
  rw [sides]
  exact le_inf (le_iInf fun i => impI (l i)) (le_iInf fun j => impI (r j))

theorem memI (i : y.idx) (hi : p ≤ y.wt i) (he : p ≤ equal x (y.sub i)) :
    p ≤ mem x y := le_iSup_of_le i (le_inf hi he)

theorem memE (h : p ≤ mem x y)
    (k : ∀ i, ∀ q ≤ p, q ≤ y.wt i → q ≤ equal x (y.sub i) → q ≤ b) :
    p ≤ b := casesJoin h (fun i q l m => k i q l (m.trans inf_le_left) (m.trans inf_le_right))

theorem eqR (x : Name B) (p : B) : p ≤ equal x x := by
  induction x generalizing p with
  | mk I w s ih =>
    apply eqI <;> intro i q _l h <;> exact memI i h (ih i q)

@[simp] theorem equal_self (x : Name B) : equal x x = ⊤ := top_unique (eqR _ _)

theorem child (y : Name B) (i : y.idx) : y.wt i ≤ mem (y.sub i) y :=
  memI i le_rfl (eqR _ _)

theorem chain (h : p ≤ equal x y) (g : p ≤ equal y z) : p ≤ equal x z := by
  induction x generalizing p y z with
  | mk I w s ih =>
    apply eqI
    · intro i q l qi
      apply memE (left (l.trans h) i qi)
      intro j r m rj e
      apply memE (left ((m.trans l).trans g) j rj)
      intro k t n tk d
      exact memI k tk (ih i (n.trans e) d)
    · intro k q l qk
      apply memE (left (sym (l.trans g)) k qk)
      intro j r m rj e
      apply memE (left (sym ((m.trans l).trans h)) j rj)
      intro i t n ti d
      exact memI i ti (sym (ih i (sym d) (sym (n.trans e))))

theorem move (h : p ≤ equal x y) (a : p ≤ mem x z) : p ≤ mem y z := by
  apply memE a
  intro i q l qi e
  exact memI i qi (chain (sym (l.trans h)) e)

theorem transport (h : p ≤ equal y z) (a : p ≤ mem x y) : p ≤ mem x z := by
  apply memE a
  intro i q l qi e
  exact move (sym e) (left (l.trans h) i qi)

theorem ext
    (l : ∀ t, ∀ q ≤ p, q ≤ mem t x → q ≤ mem t y)
    (r : ∀ t, ∀ q ≤ p, q ≤ mem t y → q ≤ mem t x) : p ≤ equal x y :=
  eqI (fun i q h u => l _ q h (u.trans (child _ i)))
      (fun i q h u => r _ q h (u.trans (child _ i)))

end Name
end
end BV
