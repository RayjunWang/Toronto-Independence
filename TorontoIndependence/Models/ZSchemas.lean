import TorontoIndependence.Models.ZSemantics

/-!
# Parameters and the ZFC schemas

Any formula with one or two additional free variables has a congruent
Boolean value, uniformly in those variables. The assignments to the
other variables are parameters from the ordinary quotient.
-/
namespace BV
open Name Sets
universe u v
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

structure Cong₂ (f : Name B → Name B → B) : Prop where
  fst : ∀ y, Cong (fun x => f x y)
  snd : ∀ x, Cong (f x)

namespace Ultra
variable (U : Ultra B)

def represents (P : U.World → Prop) (f : Name B → B) :=
  Cong f ∧ ∀ x, U.yes (f x) ↔ P (U.read x)

def represents₂ (P : U.World → U.World → Prop) (f : Name B → Name B → B) :=
  Cong₂ f ∧ ∀ x y, U.yes (f x y) ↔ P (U.read x) (U.read y)

theorem represent_unary (φ : L.Formula (Option ℕ)) (v : ℕ → U.World) :
    ∃ f, U.represents (unary φ v) f := by
  choose a ha using fun i => U.rep (v i)
  let w (x : Name B) (s : Option ℕ) := Option.elim s x a
  refine ⟨fun x => value (w x) φ default,?_,?_⟩
  · apply respects_value φ w (fun _ => default) _ (fun i => .const _)
    rintro (_|i)
    · exact .id
    · exact .const (a i)
  · intro x
    have e : U.read ∘ w x = fun s => Option.elim s (U.read x) v := by
      funext s
      cases s with
      | none => rfl
      | some i => exact ha i
    have emp : U.read ∘ (default : Fin 0 → Name B) = default := Subsingleton.elim _ _
    exact (U.satisfies φ (w x) default).trans (by rw [e,emp]; rfl)

theorem represent_binary (φ : L.Formula (Option (Option ℕ))) (v : ℕ → U.World) :
    ∃ f, U.represents₂ (binary φ v) f := by
  choose a ha using fun i => U.rep (v i)
  let w (x y : Name B) (s : Option (Option ℕ)) :=
    Option.elim s x (fun t => Option.elim t y a)
  refine ⟨fun x y => value (w x y) φ default,⟨?_,?_⟩,?_⟩
  · intro y
    apply respects_value φ (fun x => w x y) (fun _ => default) _ (fun i => .const _)
    rintro (_|i)
    · exact .id
    · exact .const (Option.elim i y a)
  · intro x
    apply respects_value φ (w x) (fun _ => default) _ (fun i => .const _)
    rintro (_|_|i)
    · exact .const x
    · exact .id
    · exact .const (a i)
  · intro x y
    have e : U.read ∘ w x y = fun s =>
        Option.elim s (U.read x) (fun t => Option.elim t (U.read y) v) := by
      funext s
      rcases s with (_|_|i)
      · rfl
      · rfl
      · exact ha i
    have emp : U.read ∘ (default : Fin 0 → Name B) = default := Subsingleton.elim _ _
    exact (U.satisfies φ (w x y) default).trans (by rw [e,emp]; rfl)

end Ultra
end
end BV
