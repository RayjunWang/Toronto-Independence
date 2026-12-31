import TorontoIndependence.Models.PClosure

/-!
# Internal relations and the ZFC axioms in L

We use an internal well-order of the union to represent a choice
function. The choices form a graph by separation.
-/
namespace Inner
open Constructible.Model Constructible.ContinuumFormula Sets Text
noncomputable section

theorem relation {α : Type} [DecidableEq α] (A C : K) (v : α → K)
    (f : (α → O3 α) → O3 α → O3 α → L.Formula (O3 α))
    (R : K → K → Prop)
    (spec : ∀ t x y, (f (some ∘ some ∘ some) (some none) none).Realize
      (extend (extend (extend v t) x) y) ↔ R x y) :
    ∃ g : K, IsGraphBetween lCarrierMem g A C ∧
      ∀ x y : K, Edge g x y ↔ x ∈ A ∧ y ∈ C ∧ R x y := by
  have form : ∃ g : K, ∀ t : K, t ∈ g ↔ t ∈ prod A C ∧ ∃ x y, Ordered t x y ∧ R x y := by
    apply cut (prod A C) v (fun l t => both fun r x y => ordered (r t) x y ⊓ f (r ∘ l) x y)
    intro t
    simp only [both,ex_realize,FirstOrder.Language.Formula.realize_inf,ordered_read,
      Function.comp_apply,ext_old,ext_new]
    exact exists_congr fun x => exists_congr fun y => and_congr_right' (spec t x y)
  obtain ⟨g,m⟩ := form
  refine ⟨g,?_,?_⟩
  · intro t h
    obtain ⟨x,y,u,k,s⟩ := prod_iff.mp ((m t).mp h).1
    exact ⟨_,u,_,k,ordered_iff.mp (ordered_eq.mpr s)⟩
  · intro x y
    rw [edge_op,m,op_mem]
    constructor
    · rintro ⟨⟨a,b⟩,u,w,k,t⟩
      obtain ⟨rfl,rfl⟩ := op_inj.mp (ordered_eq.mp k)
      exact ⟨a,b,t⟩
    · rintro ⟨a,b,t⟩
      exact ⟨⟨a,b⟩,x,y,ordered_eq.mpr rfl,t⟩

theorem choice_axiom (A : K) (h : ∀ x, x ∈ A → ∃ y, y ∈ x) :
    ∃ g : K, ChoiceGraph A g := by
  have union : ∃ b : K, ∀ y : K, y ∈ b ↔ ∃ x, x ∈ A ∧ y ∈ x :=
    (show ∀ a : K, ∃ b : K, ∀ y : K, y ∈ b ↔ ∃ x, x ∈ a ∧ y ∈ x from axioms .union) A
  obtain ⟨b,m⟩ := union
  obtain ⟨w,order⟩ :=
    modelsInternalWellOrdering_of_allStages allStagesInternallyWellOrdered_of_historyData b
  have : IsWellOrder (InternalCarrier b) (graphRelOn w b) := order
  let min := fun x y : K => y ∈ x ∧ ∀ z : K, z ∈ x → ¬ Edge w z y
  have sat : ∀ x, x ∈ A → ∃! y, min x y := by
    intro x a
    have sub (y : K) (n : y ∈ x) : y ∈ b := (m y).mpr ⟨_,a,n⟩
    have live : {i : InternalCarrier b | i.val ∈ x}.Nonempty := by
      obtain ⟨y,n⟩ := h _ a
      exact ⟨⟨y,sub y n⟩,n⟩
    obtain ⟨i,mi,k⟩ := (IsWellFounded.wf (r := graphRelOn w b)).has_min _ live
    have t : min x i.val := ⟨mi,fun z n u => k ⟨z,sub z n⟩ n (edge_op.mp u)⟩
    refine ⟨i.val,t,?_⟩
    intro y u
    let j : InternalCarrier b := ⟨y,sub _ u.1⟩
    rcases trichotomous_of (graphRelOn w b) i j with a|a|a
    · exact False.elim (u.2 _ mi (edge_op.mpr a))
    · exact congrArg Subtype.val a.symm
    · exact False.elim (k j u.1 a)
  obtain ⟨g,between,s⟩ := relation A b (fun _ : Unit => w)
    (fun l x y => belongs y x ⊓ (uni fun r z => belongs z (r x) ⟶ₛ
       (edge (r (l ())) z (r y)).not)) min (by intro t x y; simp [min])
  refine ⟨g,?_,?_⟩
  · intro t k
    obtain ⟨x,a,y,_,d⟩ := between t k
    have E : Edge g x y := ⟨t,k,ordered_iff.mpr d⟩
    exact ⟨x,y,a,((s _ _).mp E).2.2.1,ordered_iff.mpr d⟩
  · intro x a
    obtain ⟨y,n,u⟩ := sat x a
    exact ⟨y,n.1,(s _ _).mpr ⟨a,(m _).mpr ⟨_,a,n.1⟩,n⟩,fun z e => u z ((s _ _).mp e).2.2⟩

theorem zfc : Sets.ZFC K where
  ext := ext
  empty := axioms .emptySet
  pair := axioms .pairing
  union := axioms .union
  power := axioms .powerSet
  infinity := axioms .infinity
  regularity := axioms .foundation
  choice := choice_axiom
  separation := fun φ v a => select φ v a
  collection := fun φ v a => Inner.collection a (binary φ v)
  replacement := Inner.replacement

end
end Inner
