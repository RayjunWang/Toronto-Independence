import Mathlib.ModelTheory.Semantics

/-!
# The target axioms

This file has no Boolean-algebra parameters. A model has an ordinary
domain, actual equality, and one binary relation. The axiom schemas
range over Mathlib formulas of the pure membership language, with
arbitrary parameters. All set quantifiers in the axioms range over M.
-/
open FirstOrder
namespace Sets

inductive Symbol : ℕ → Type
  | belongs : Symbol 2

def L : Language := ⟨fun _ => Empty, Symbol⟩

variable {M : Type*} [Membership M M]

instance universeOfSets : L.Structure M where
  funMap := fun {_} f => nomatch (show Empty from f)
  RelMap := fun {n} f =>
    match (show Symbol n from f) with
    | .belongs => fun v => v 0 ∈ v 1

def Pair (t x y : M) := ∀ z, z ∈ t ↔ z = x ∨ z = y

def Ordered (t x y : M) := ∃ a b, Pair a x x ∧ Pair b x y ∧ Pair t a b

def Edge (g x y : M) := ∃ t, t ∈ g ∧ Ordered t x y

def IsSub (x y : M) := ∀ z, z ∈ x → z ∈ y

def IsEmpty (x : M) := ∀ z, z ∉ x

def Successor (x y : M) := ∀ z, z ∈ y ↔ z ∈ x ∨ z = x

def ChoiceGraph (A g : M) :=
  (∀ t, t ∈ g → ∃ x y, x ∈ A ∧ y ∈ x ∧ Ordered t x y) ∧
  (∀ x, x ∈ A → ∃ y, y ∈ x ∧ Edge g x y ∧ ∀ z, Edge g x z → z = y)

def unary (φ : L.Formula (Option ℕ)) (v : ℕ → M) (x : M) :=
  φ.Realize (fun a => Option.elim a x v)

def binary (φ : L.Formula (Option (Option ℕ))) (v : ℕ → M) (x y : M) :=
  φ.Realize (fun a => Option.elim a x (fun b => Option.elim b y v))

/-- Standard ZFC with separation, collection and functional replacement
all displayed, including parameters. In the binary schema, the first
argument is the input. The graph convention is Kuratowski's. -/
structure ZFC (M : Type*) [Membership M M] : Prop where
  ext : ∀ {x y : M}, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  empty : ∃ x : M, IsEmpty x
  pair : ∀ x y : M, ∃ t, Pair t x y
  union : ∀ x : M, ∃ t : M, ∀ z : M, z ∈ t ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : M, ∃ t : M, ∀ z : M, z ∈ t ↔ IsSub z x
  infinity : ∃ t : M, (∃ e, e ∈ t ∧ IsEmpty e) ∧ ∀ x, x ∈ t → ∃ y, y ∈ t ∧ Successor x y
  regularity : ∀ x : M, (∃ z, z ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ x → z ∉ y
  choice : ∀ A : M, (∀ x, x ∈ A → ∃ y, y ∈ x) → ∃ g, ChoiceGraph A g
  separation : ∀ (φ : L.Formula (Option ℕ)) (v : ℕ → M) (A : M),
    ∃ S : M, ∀ x : M, x ∈ S ↔ x ∈ A ∧ unary φ v x
  collection : ∀ (φ : L.Formula (Option (Option ℕ))) (v : ℕ → M) (A : M),
    (∀ x, x ∈ A → ∃ y, binary φ v x y) →
    ∃ S : M, ∀ x : M, x ∈ A → ∃ y, y ∈ S ∧ binary φ v x y
  replacement : ∀ (φ : L.Formula (Option (Option ℕ))) (v : ℕ → M) (A : M),
    (∀ x, x ∈ A → ∃! y, binary φ v x y) →
    ∃ S : M, ∀ y : M, y ∈ S ↔ ∃ x, x ∈ A ∧ binary φ v x y

theorem ZFC.inhabited (h : ZFC M) : Nonempty M := h.empty.elim fun x _ => ⟨x⟩

end Sets
