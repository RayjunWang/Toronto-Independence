import TorontoIndependence.Models.ZPairs
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Choosing the first occurrence of a member

Different list entries can coincide on a nonzero Boolean condition.
Disjointify by a ground well-order of the list of children. This
works even for mixed elements of the quotient.
-/
namespace BV.Name
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]
variable {a x y : Name B} {p b : B}

def earlier (a : Name B) (i : a.idx) : B :=
  ⨆ j : {j // WellOrderingRel j i}, a.wt j.val ⊓ equal (a.sub i) (a.sub j.val)

def first (a : Name B) (i : a.idx) : B := a.wt i ⊓ (earlier a i)ᶜ

theorem no_earlier {i j : a.idx} (r : WellOrderingRel j i)
    (h : p ≤ first a i) (g : p ≤ first a j) (e : p ≤ equal (a.sub i) (a.sub j)) :
    p ≤ b := by
  have l : p ≤ earlier a i := le_iSup_of_le (⟨j,r⟩ : {j // WellOrderingRel j i})
    (le_inf (g.trans inf_le_left) e)
  exact clash l (h.trans inf_le_right)

theorem same_first {i j : a.idx}
    (h : p ≤ first a i) (g : p ≤ first a j) (e : p ≤ equal (a.sub i) (a.sub j))
    (k : i = j → p ≤ b) : p ≤ b := by
  rcases trichotomous_of WellOrderingRel i j with ij|ij|ji
  · exact no_earlier ij g h (sym e)
  · exact k ij
  · exact no_earlier ji h g e

theorem firstE (m : p ≤ mem x a)
    (k : ∀ i, ∀ q ≤ p, q ≤ first a i → q ≤ equal x (a.sub i) → q ≤ b) : p ≤ b := by
  apply memE m
  intro i
  induction i using (IsWellFounded.wf (r := @WellOrderingRel a.idx)).induction with
  | h i ih =>
    intro q l w e
    apply byParts (earlier a i)
    · intro s t d
      apply casesJoin d
      intro j u r z
      exact ih j.val j.property u ((r.trans t).trans l) (z.trans inf_le_left)
        (chain ((r.trans t).trans e) (z.trans inf_le_right))
    · intro s t n
      exact k i s (t.trans l) (le_inf (t.trans w) n) (t.trans e)

def selection (a : Name B) (w : a.idx → Name B) :=
  mk a.idx (first a) (fun i => op (a.sub i) (w i))

theorem selectionE {w : a.idx → Name B} (h : p ≤ edge (selection a w) x y)
    (k : ∀ i, ∀ q ≤ p, q ≤ first a i → q ≤ equal x (a.sub i) → q ≤ equal y (w i) → q ≤ b) :
    p ≤ b := by
  apply memE h
  intro i q l t e
  exact k i q l t (op_fst e) (op_snd e)

theorem selection_unique {w : a.idx → Name B} {z : Name B}
    (h : p ≤ edge (selection a w) x y) (k : p ≤ edge (selection a w) x z) :
    p ≤ equal y z := by
  apply selectionE h
  intro i q l s e d
  apply selectionE (l.trans k)
  intro j r t u f v
  apply same_first (t.trans s) u (chain (sym (t.trans e)) f)
  rintro rfl
  exact chain (t.trans d) (sym v)

theorem selection_total (w : a.idx → Name B) (m : p ≤ mem x a) :
    p ≤ ⨆ y, edge (selection a w) x y := by
  apply firstE m
  intro i q _ s e
  apply le_iSup_of_le (w i)
  exact memI (y := selection a w) i s (opI e (eqR _ _))

end
end BV.Name
