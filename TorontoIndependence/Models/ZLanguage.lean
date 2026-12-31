import TorontoIndependence.Models.ZTarget

/-!
# Formulas of the membership language

A binder passes a renaming for the old variables and the new variable
to its body. This makes the use of the standard de Bruijn syntax of
Mathlib explicit and avoids variable capture.
-/
namespace Sets.Text
open FirstOrder Language
universe u
noncomputable section
variable {α β : Type} {M : Type u} [Membership M M]

def belongs (x y : α) : L.Formula α :=
  .rel Symbol.belongs ![.var (.inl x),.var (.inl y)]

def same (x y : α) : L.Formula α := (Term.var x).equal (Term.var y)

def up (x : Option α) : α ⊕ Unit := Option.elim x (.inr ()) Sum.inl

def uni (f : (α → Option α) → Option α → L.Formula (Option α)) : L.Formula α :=
  Formula.iAlls Unit (Formula.relabel up (f some none))

def ex (f : (α → Option α) → Option α → L.Formula (Option α)) : L.Formula α :=
  (uni (fun l x => (f l x).not)).not

def two (f : (α → Option (Option α)) → Option (Option α) → Option (Option α) →
    L.Formula (Option (Option α))) : L.Formula α :=
  uni fun l x => uni fun r y => f (r ∘ l) (r x) y

def both (f : (α → Option (Option α)) → Option (Option α) → Option (Option α) →
    L.Formula (Option (Option α))) : L.Formula α :=
  ex fun l x => ex fun r y => f (r ∘ l) (r x) y

abbrev O3 (α : Type) := Option (Option (Option α))

def three (f : (α → O3 α) → O3 α → O3 α → O3 α → L.Formula (O3 α)) : L.Formula α :=
  two fun l x y => uni fun r z => f (r ∘ l) (r x) (r y) z

def extend (v : α → M) (x : M) := fun t : Option α => Option.elim t x v

omit [Membership M M] in
@[simp] theorem ext_old {v : α → M} {x : M} {i : α} : extend v x (some i) = v i := rfl
omit [Membership M M] in
@[simp] theorem ext_new {v : α → M} {x : M} : extend v x none = x := rfl

@[simp] theorem belongs_realize {x y : α} {v : α → M} :
    (belongs x y).Realize v ↔ v x ∈ v y := Iff.rfl

@[simp] theorem same_realize {x y : α} {v : α → M} :
    (same x y).Realize v ↔ v x = v y := Iff.rfl

@[simp] theorem uni_realize {f : (α → Option α) → Option α → L.Formula (Option α)}
    {v : α → M} : (uni f).Realize v ↔ ∀ x, (f some none).Realize (extend v x) := by
  rw [uni,Formula.realize_iAlls]
  have k (i : Unit → M) : Sum.elim v i ∘ up = extend v (i ()) := by
    funext t
    cases t <;> rfl
  constructor
  · intro h x
    have a := Formula.realize_relabel.mp (h fun _ => x)
    rw [k] at a
    exact a
  · intro h i
    rw [Formula.realize_relabel]
    exact (congrArg (Formula.Realize (f some none)) (k i)).symm ▸ h (i ())

@[simp] theorem ex_realize {f : (α → Option α) → Option α → L.Formula (Option α)}
    {v : α → M} : (ex f).Realize v ↔ ∃ x, (f some none).Realize (extend v x) := by
  simp only [ex,Formula.realize_not,uni_realize,not_forall,not_not]

/-- Universal closure over the finitely many parameters actually used. -/
def close [DecidableEq α] (f : L.Formula α) : L.Sentence := f.not.exClosure.not

theorem closes [Nonempty M] [DecidableEq α] (f : L.Formula α) :
    M ⊨ close f ↔ ∀ v : α → M, f.Realize v := by
  rw [close,Sentence.realize_not,Formula.realize_exClosure]
  constructor
  · intro k v
    by_contra h
    apply k
    exact ⟨fun i => v i, (BoundedFormula.realize_restrictFreeVar (φ := f.not)
      (f := id) (v := fun i => v i) (v' := v) (fun _ => rfl)).mpr (Formula.realize_not.mpr h)⟩
  · rintro h ⟨v,k⟩
    let v' := fun a => if m : a ∈ f.not.freeVarFinset then v ⟨a,m⟩
      else Classical.choice (inferInstance : Nonempty M)
    have t : Formula.Realize f.not v' :=
      (BoundedFormula.realize_restrictFreeVar (φ := f.not)
        (f := id) (v := v) (v' := v') (by intro i; simp only [v',dif_pos i.property,id])).mp k
    exact Formula.realize_not.mp t (h v')

end
end Sets.Text
