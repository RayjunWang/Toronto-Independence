import TorontoIndependence.Models.ZTextSchemas

/-!
# ZFC as a FirstOrder.Language.Theory

The next equivalence checks the correspondence between the ordinary
model definition and the deep encoding, for every membership structure.
No Boolean variables or forcing assumptions are in these definitions.
-/
namespace Sets.Text
open FirstOrder Language

inductive Axiom : L.Sentence → Prop
  | ext : Axiom extensionality
  | empty : Axiom emptySet
  | pair : Axiom pairing
  | union : Axiom union
  | power : Axiom powerset
  | infinity : Axiom infinity
  | regular : Axiom regularity
  | choice : Axiom choice
  | separate (φ : Pred) : Axiom (separation φ)
  | collect (φ : Rel) : Axiom (collection φ)
  | replace (φ : Rel) : Axiom (replacement φ)

def theory : L.Theory := {φ | Axiom φ}

theorem exact_theory (M : Type*) [Membership M M] : M ⊨ theory ↔ ZFC M := by
  rw [Theory.model_iff]
  constructor
  · intro h
    have f : ∀ {φ}, Axiom φ → M ⊨ φ := fun {φ} k => h φ k
    have e := emptySet_read.mp (f .empty)
    have : Nonempty M := e.elim fun x _ => ⟨x⟩
    exact {
      ext := fun {x y} => ext_read.mp (f .ext) x y
      empty := e
      pair := pairing_read.mp (f .pair)
      union := union_set_read.mp (f .union)
      power := power_read.mp (f .power)
      infinity := infinity_read.mp (f .infinity)
      regularity := regularity_read.mp (f .regular)
      choice := choice_read.mp (f .choice)
      separation := fun φ => sep_read.mp (f (.separate φ))
      collection := fun φ => coll_read.mp (f (.collect φ))
      replacement := fun φ => repl_read.mp (f (.replace φ))
    }
  · intro h φ k
    have : Nonempty M := h.inhabited
    change Axiom φ at k
    cases k with
    | ext => exact ext_read.mpr (fun _ _ => h.ext)
    | empty => exact emptySet_read.mpr h.empty
    | pair => exact pairing_read.mpr h.pair
    | union => exact union_set_read.mpr h.union
    | power => exact power_read.mpr h.power
    | infinity => exact infinity_read.mpr h.infinity
    | regular => exact regularity_read.mpr h.regularity
    | choice => exact choice_read.mpr h.choice
    | separate ψ => exact sep_read.mpr (h.separation ψ)
    | collect ψ => exact coll_read.mpr (h.collection ψ)
    | replace ψ => exact repl_read.mpr (h.replacement ψ)

end Sets.Text
