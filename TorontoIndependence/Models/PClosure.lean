import TorontoIndependence.Models.PBridge
import ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryGraphSystem
import ConstructibleUniverse.SetTheory.ZFC.Constructible.InternalProductInjections

/-!
# Closure of L and the two Kuratowski pair predicates
-/
namespace Inner
open Constructible Constructible.Model Constructible.ContinuumFormula Sets
noncomputable section
variable {a b t g x y : K}

theorem collection (A : K) (P : K → K → Prop) (h : ∀ x, x ∈ A → ∃ y, P x y) :
    ∃ S : K, ∀ x, x ∈ A → ∃ y, y ∈ S ∧ P x y := by
  let lift (x : A.val) : K := ⟨x.val,mem_L_of_mem x.property A.property⟩
  choose f hf using fun x : A.val => h (lift x) x.property
  let ranks := fun x => stageOf (f x).val (f x).property
  refine ⟨stageLCarrier (⨆ i, ranks i),?_⟩
  intro x m
  let i : A.val := ⟨x.val,m⟩
  exact ⟨f i,LStageZF_mono (Ordinal.le_iSup ranks i) (mem_LStageZF_stageOf _ _),hf i⟩

open Sets.Text in
theorem replacement (φ : Text.Rel) (v : ℕ → K) (A : K)
    (h : ∀ x, x ∈ A → ∃! y, binary φ v x y) :
    ∃ S : K, ∀ y, y ∈ S ↔ ∃ x, x ∈ A ∧ binary φ v x y := by
  obtain ⟨b,w⟩ := collection A (binary φ v) (fun x m => (h x m).exists)
  let env := Text.extend v A
  let pred : Sets.L.Formula (Option (Option ℕ)) :=
    Text.ex fun l x => belongs x (l (some none)) ⊓ use₂ φ (l ∘ some ∘ some) x (l none)
  obtain ⟨s,t⟩ := select pred env b
  have spec : ∀ y, pred.Realize (Text.extend env y) ↔ ∃ x, x ∈ A ∧ binary φ v x y := by
    intro y
    simp [pred,env]
  refine ⟨s,?_⟩
  intro y
  rw [t,spec]
  apply and_iff_right_of_imp
  rintro ⟨x,m,q⟩
  obtain ⟨z,n,k⟩ := w _ m
  exact (h x m).unique k q ▸ n

abbrev op := @orderedPairLCarrier.{1}
abbrev prod := @prodLCarrier.{1}

theorem pair_eq : Pair t a b ↔ t = pairLCarrier a b :=
  ⟨fun h => ext fun z => (h z).trans (mem_pairLCarrier_iff a b z).symm,
    by rintro rfl; exact mem_pairLCarrier_iff _ _⟩

theorem op_as_pair (a b : K) :
    op a b = pairLCarrier (pairLCarrier a a) (pairLCarrier a b) := by
  apply Subtype.ext
  change ZFSet.pair a.val b.val = ({{a.val,a.val},{a.val,b.val}} : ZFSet)
  rw [ZFSet.pair_eq_singleton]
  rfl

theorem ordered_eq : Ordered t a b ↔ t = op a b := by
  simp only [Ordered,pair_eq,op_as_pair]
  exact ⟨by rintro ⟨_,_,rfl,rfl,rfl⟩; rfl,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem ordered_iff : Ordered t a b ↔ IsKuratowskiPairOf lCarrierMem t a b :=
  ordered_eq.trans (Subtype.coe_injective.eq_iff.symm.trans
    (isKuratowskiPairOf_lCarrier_iff t a b).symm)

theorem edge_op : Edge g a b ↔ op a b ∈ g := by
  simp only [Edge,ordered_eq]
  exact ⟨by rintro ⟨_,m,rfl⟩; exact m, fun m => ⟨_,m,rfl⟩⟩

theorem edge_iff : Edge g a b ↔ GraphValue lCarrierMem g a b :=
  edge_op.trans (graphValue_lCarrier_iff_graphRel _ _ _).symm

theorem op_inj : op x y = op a b ↔ x = a ∧ y = b := by
  constructor
  · intro eq
    obtain ⟨l,r⟩ := ZFSet.pair_inj.mp (congrArg Subtype.val eq)
    exact ⟨Subtype.ext l,Subtype.ext r⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem prod_iff : t ∈ prod a b ↔ ∃ x y, x ∈ a ∧ y ∈ b ∧ t = op x y := by
  constructor
  · intro h
    obtain ⟨x,m,y,n,e⟩ := ZFSet.mem_prod.mp h
    exact ⟨⟨x,mem_L_of_mem m a.property⟩,⟨y,mem_L_of_mem n b.property⟩,m,n,Subtype.ext e⟩
  · rintro ⟨x,y,m,n,rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨m,n⟩

theorem op_mem : op x y ∈ prod a b ↔ x ∈ a ∧ y ∈ b := ZFSet.pair_mem_prod

end
end Inner
