import TorontoIndependence.Statement.Sentence
import TorontoIndependence.Statement.Topology
import TorontoIndependence.Models.ZAlignment

set_option autoImplicit false

namespace TorontoIndependence
open FirstOrder Language
universe u

namespace Code
open Sets
noncomputable section
variable {α : Type} {M : Type u} [Membership M M]

local instance membershipStructure : Language.setTheory.Structure M :=
  setTheoryStructure (fun x y : M => x ∈ y)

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

section
variable {v : α → M} {t a b g : α}

@[simp] theorem sub_read : (sub a b).Realize v ↔ IsSub (v a) (v b) := by
  simp [sub,IsSub]

@[simp] theorem empty_read : (empty a).Realize v ↔ Sets.IsEmpty (v a) := by
  simp [empty,Sets.IsEmpty]

@[simp] theorem pair_read : (pair t a b).Realize v ↔ Pair (v t) (v a) (v b) := by
  simp [pair,Pair]

@[simp] theorem ordered_read : (ordered t a b).Realize v ↔ Ordered (v t) (v a) (v b) := by
  simp [ordered,Ordered,both]

@[simp] theorem edge_read : (edge g a b).Realize v ↔ Edge (v g) (v a) (v b) := by
  simp [edge,Edge]
end

section
variable {v : α → M} {X T w a b : α}

@[simp] theorem union_read : (isUnion w a).Realize v ↔
    ∀ x, x ∈ v w ↔ ∃ u, u ∈ v a ∧ x ∈ u := by
  simp [isUnion]

@[simp] theorem inter_read : (isInter w a b).Realize v ↔
    ∀ x, x ∈ v w ↔ x ∈ v a ∧ x ∈ v b := by
  simp [isInter]

@[simp] theorem topology_read : (topology X T).Realize v ↔ Sets.Topology (v X) (v T) := by
  simp only [topology,uni_realize,ex_realize,two,Function.comp_apply,ext_old,ext_new,
    Formula.realize_inf,Formula.realize_imp,sub_read,empty_read,belongs_realize,
    inter_read,union_read]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun t => ⟨t.subsets,t.empty,t.full,t.inter,t.union⟩⟩

@[simp] theorem hausdorff_read : (hausdorff X T).Realize v ↔ Hausdorff (v X) (v T) := by
  simp [hausdorff,two,both,Hausdorff]

@[simp] theorem discrete_read : (discrete X T).Realize v ↔ Discrete (v X) (v T) := by
  simp [discrete,Discrete]
end

section
variable {v : α → M} {X Y T g a b : α}

@[simp] theorem bijection_read :
    (bijection X Y g).Realize v ↔ Bijection (v X) (v Y) (v g) := by
  simp only [bijection,three,two,both,uni_realize,ex_realize,ext_new,ext_old,Function.comp_apply,
    Formula.realize_inf,Formula.realize_imp,belongs_realize,same_realize,ordered_read,edge_read]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun t => ⟨t.pairs,t.total,t.onto,t.function,t.injective⟩⟩

@[simp] theorem corresponding_read : (corresponding X Y g a b).Realize v ↔
    ∀ x y, x ∈ v X → y ∈ v Y → Edge (v g) x y → (x ∈ v a ↔ y ∈ v b) := by
  simp [corresponding,two]

@[simp] theorem homeomorphism_read :
    (homeomorphism X Y T g).Realize v ↔ Homeomorphism (v X) (v Y) (v T) (v g) := by
  simp only [homeomorphism,uni_realize,ex_realize,ext_new,ext_old,Formula.realize_imp,
    Formula.realize_inf,belongs_realize,bijection_read,corresponding_read]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun t => ⟨t.toBijection,t.continuous,t.openMap⟩⟩

@[simp] theorem toronto_read : (toronto X T).Realize v ↔ TorontoSpace (v X) (v T) := by
  simp [toronto,TorontoSpace,Equinumerous]
end

theorem interpretation (M : Type*) [Membership M M] :
    M ⊨ existence ↔ ¬ Sets.Assertion M := by
  simp [Sentence.Realize, existence, both, Sets.Assertion]

end
end Code

end TorontoIndependence
