import TorontoIndependence.Models.ZLanguage

/-!
# The basic predicates as actual Mathlib formulas
-/
namespace Sets.Text
open FirstOrder Language
noncomputable section
variable {α : Type} {M : Type*} [Membership M M]
scoped infixr:50 " ⟶ₛ " => FirstOrder.Language.Formula.imp
scoped infix:49 " ↔ₛ " => FirstOrder.Language.Formula.iff

def sub (a b : α) : L.Formula α :=
  uni fun l x => belongs x (l a) ⟶ₛ belongs x (l b)

def empty (a : α) : L.Formula α :=
  uni fun l x => (belongs x (l a)).not

def pair (t a b : α) : L.Formula α :=
  uni fun l x => belongs x (l t) ↔ₛ same x (l a) ⊔ same x (l b)

def succ (a b : α) : L.Formula α :=
  uni fun l x => belongs x (l b) ↔ₛ belongs x (l a) ⊔ same x (l a)

def ordered (t a b : α) : L.Formula α :=
  both fun l x y => pair x (l a) (l a) ⊓ (pair y (l a) (l b) ⊓ pair (l t) x y)

def edge (g a b : α) : L.Formula α :=
  ex fun l t => belongs t (l g) ⊓ ordered t (l a) (l b)

variable {v : α → M} {t a b g : α}

@[simp] theorem sub_read : (sub a b).Realize v ↔ IsSub (v a) (v b) := by
  simp [sub,IsSub]

@[simp] theorem empty_read : (empty a).Realize v ↔ Sets.IsEmpty (v a) := by
  simp [empty,Sets.IsEmpty]

@[simp] theorem pair_read : (pair t a b).Realize v ↔ Pair (v t) (v a) (v b) := by
  simp [pair,Pair]

@[simp] theorem succ_read : (succ a b).Realize v ↔ Successor (v a) (v b) := by
  simp [succ,Successor]

@[simp] theorem ordered_read : (ordered t a b).Realize v ↔ Ordered (v t) (v a) (v b) := by
  simp [ordered,Ordered,both]

@[simp] theorem edge_read : (edge g a b).Realize v ↔ Edge (v g) (v a) (v b) := by
  simp [edge,Edge]

end
end Sets.Text
