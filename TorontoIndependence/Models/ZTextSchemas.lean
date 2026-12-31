import TorontoIndependence.Models.ZFinite

/-!
# All instances, with parameters, of the three schemas
-/
namespace Sets.Text
open FirstOrder Language
noncomputable section
variable {α : Type} {M : Type*} [Membership M M]

abbrev Pred := L.Formula (Option ℕ)
abbrev Rel := L.Formula (Option (Option ℕ))

def use₁ (φ : Pred) (l : ℕ → α) (x : α) :=
  Formula.relabel (fun s => Option.elim s x l) φ

def use₂ (φ : Rel) (l : ℕ → α) (x y : α) :=
  Formula.relabel (fun s => Option.elim s x (fun t => Option.elim t y l)) φ

@[simp] theorem use₁_read {φ : Pred} {v : α → M} {l : ℕ → α} {x : α} :
    (use₁ φ l x).Realize v ↔ unary φ (fun n => v (l n)) (v x) := by
  have eq : v ∘ (fun s => Option.elim s x l) =
      fun s => Option.elim s (v x) (fun n => v (l n)) := by
    funext s
    cases s <;> rfl
  rw [use₁,Formula.realize_relabel,eq]
  rfl

@[simp] theorem use₂_read {φ : Rel} {v : α → M} {l : ℕ → α} {x y : α} :
    (use₂ φ l x y).Realize v ↔ binary φ (fun n => v (l n)) (v x) (v y) := by
  have eq : v ∘ (fun s => Option.elim s x (fun t => Option.elim t y l)) =
      fun s => Option.elim s (v x) (fun t => Option.elim t (v y) (fun n => v (l n))) := by
    funext s
    rcases s with (_|_|_) <;> rfl
  rw [use₂,Formula.realize_relabel,eq]
  rfl

def separation (φ : Pred) : L.Sentence :=
  close (uni fun l A => ex fun r S => uni fun h x =>
    belongs x (h S) ↔ₛ belongs x (h (r A)) ⊓ use₁ φ (h ∘ r ∘ l) x)

def collection (φ : Rel) : L.Sentence :=
  close (uni fun l A =>
    (uni fun r x => belongs x (r A) ⟶ₛ ex (fun h y => use₂ φ (h ∘ r ∘ l) (h x) y)) ⟶ₛ
    (ex fun r S => uni fun h x => belongs x (h (r A)) ⟶ₛ
      ex (fun t y => belongs y (t (h S)) ⊓ use₂ φ (t ∘ h ∘ r ∘ l) (t x) y)))

def replacement (φ : Rel) : L.Sentence :=
  close (uni fun l A =>
    (uni fun r x => belongs x (r A) ⟶ₛ
      ex (fun h y => use₂ φ (h ∘ r ∘ l) (h x) y ⊓
        (uni fun t z => use₂ φ (t ∘ h ∘ r ∘ l) (t (h x)) z ⟶ₛ same z (t y)))) ⟶ₛ
    (ex fun r S => uni fun h y => belongs y (h S) ↔ₛ
      ex (fun t x => belongs x (t (h (r A))) ⊓ use₂ φ (t ∘ h ∘ r ∘ l) x (t y))))

variable [Nonempty M]

theorem sep_read {φ : Pred} : M ⊨ separation φ ↔
    ∀ (v : ℕ → M) (A : M), ∃ S : M, ∀ x, x ∈ S ↔ x ∈ A ∧ unary φ v x := by
  rw [separation,closes]
  simp

theorem coll_read {φ : Rel} : M ⊨ collection φ ↔
    ∀ (v : ℕ → M) (A : M), (∀ x, x ∈ A → ∃ y, binary φ v x y) →
      ∃ S : M, ∀ x, x ∈ A → ∃ y, y ∈ S ∧ binary φ v x y := by
  rw [collection,closes]
  simp

theorem repl_read {φ : Rel} : M ⊨ replacement φ ↔
    ∀ (v : ℕ → M) (A : M), (∀ x, x ∈ A → ∃! y, binary φ v x y) →
      ∃ S : M, ∀ y, y ∈ S ↔ ∃ x, x ∈ A ∧ binary φ v x y := by
  rw [replacement,closes]
  simp [ExistsUnique]

end
end Sets.Text
