import TorontoIndependence.Models.ZHomeo
import TorontoIndependence.Forcing.TTruth

/-!
# The set of points in the model

Use the canonical names of the countable ordinals. In the quotient
there may also be points which have no fixed ground label.
-/
namespace BV.Space
open Sets Name TorontoRanks
noncomputable section
variable {B : Type 1} [CompleteBooleanAlgebra B]

def pt (a : Rk) : Name B :=
  mk (Set.Iio a) (fun _ => ⊤) (fun i => pt i.val)
termination_by a.val
decreasing_by exact i.property

variable {p t : B} {x y : Name B} {a b : Rk}

theorem lower (h : a < b) (p : B) : p ≤ mem (pt a) (pt b) := by
  conv_rhs => arg 2; rw [pt]
  exact memI (⟨a,h⟩ : Set.Iio b) le_top (eqR _ _)

theorem lt_false (h : a < b) (e : p ≤ equal (pt a) (pt b)) : p ≤ t :=
  (move e (lower h p)).trans ((self_mem _).le.trans bot_le)

theorem distinct (h : a ≠ b) (e : p ≤ equal (pt a) (pt b)) : p ≤ t :=
  (lt_or_gt_of_ne h).elim (fun k => lt_false k e) (fun k => lt_false k (sym e))

theorem same (e : p ≤ equal (pt a) (pt b)) (k : a = b → p ≤ t) : p ≤ t := by
  by_cases h : a = b
  · exact k h
  · exact distinct h e

def row (f : Rk → B) := mk Rk f pt

theorem row_mem (a : Rk) (f : Rk → B) : mem (pt a) (row f) = f a := by
  apply le_antisymm
  · apply memE le_rfl
    intro i q _ w e
    apply same (b := i) e
    rintro rfl
    exact w
  · exact memI (y := row f) a le_rfl (eqR _ _)

def X : Name B := row (fun _ => ⊤)

theorem point (a : Rk) (p : B) : p ≤ mem (pt a) X := memI (y := X) a le_top (eqR _ _)

theorem points (h : p ≤ mem x X)
    (f : ∀ a : Rk, ∀ q ≤ p, q ≤ equal x (pt a) → q ≤ t) : p ≤ t :=
  memE h (fun i q l _ e => f i q l e)

theorem row_sub (f : Rk → B) (p : B) : p ≤ linked (row f) X := by
  apply ballI
  intro x q _ m
  apply memE m
  intro i r _ _ e
  exact move (sym e) (point i r)

def weights (y : Name B) (a : Rk) := mem (pt a) y

theorem row_ext (h : p ≤ linked y X) : p ≤ equal y (row (weights y)) := by
  apply Name.ext
  · intro z q l m
    apply points (linkedE (l.trans h) m)
    intro a r k e
    exact memI (y := row (weights y)) a (move e (k.trans m)) e
  · intro z q _ m
    apply memE m
    intro i r _ w e
    exact move (sym e) w

theorem ballPts {f : Name B → B} (F : Cong f) (h : p ≤ linked y X)
    (k : ∀ a : Rk, ∀ q ≤ p, q ≤ mem (pt a) y → q ≤ f (pt a)) :
    p ≤ ball y f := by
  apply ballI
  intro z q l m
  apply points (linkedE (l.trans h) m)
  intro a r n e
  exact F (sym e) (k a r (n.trans l) (move e (n.trans m)))

theorem bexPts {f : Name B → B} (F : Cong f) (h : p ≤ linked y X) (v : p ≤ bex y f) :
    p ≤ ⨆ a, weights y a ⊓ f (pt a) := by
  apply bexE v
  intro z q l m t
  apply points (linkedE (l.trans h) m)
  intro a r n e
  exact le_iSup_of_le a (le_inf (move e (n.trans m)) (F e (n.trans t)))

end
end BV.Space
