import TorontoIndependence.Models.PChoice
import ConstructibleUniverse.SetTheory.ZFC.Constructible.CondensationGCHApplication

/-!
# Comparisons of internal sizes

All injections and bijections in these comparisons are sets of L. We
use external infinitude of the actual set of members only to exclude
cardinal representatives below omega, and to handle finite spaces.
-/
namespace Inner
open Constructible Constructible.Model Constructible.ContinuumFormula
open Cardinal Set
noncomputable section

abbrev Mem (a : K) := {x : K | x ∈ a}
abbrev Big (a : K) := (Mem a).Infinite
abbrev Le (a b : K) := Injects lCarrierMem a b
abbrev Card (a : K) := IsCardinal lCarrierMem a
abbrev Eqi (a b : K) := Equinumerous lCarrierMem a b
abbrev Inj (f a b : K) := IsInjection lCarrierMem f a b
abbrev unionK := @Constructible.ContinuumFormula.unionLCarrier.{1}

variable {a b c x y g : K}

theorem represent (a : K) : ∃ k, Card k ∧ Eqi a k :=
  hasInternalCardinalRepresentatives_lCarrier a

theorem ord (h : Card a) : a.val.IsOrdinal :=
  (isVonNeumannOrdinal_lCarrier_iff _).mp h.1

theorem compare (h : Card a) (k : Card b) : a ∈ b ∨ a = b ∨ b ∈ a := by
  rcases (ord h).mem_trichotomous (ord k) with r|r|r
  · exact Or.inl r
  · exact Or.inr (Or.inl (Subtype.ext r))
  · exact Or.inr (Or.inr r)

theorem lt_sub (k : Card b) (h : a ∈ b) : Sets.IsSub a b := fun _ m =>
  (ord k).subset_of_mem h m

theorem sub_le (h : Sets.IsSub a b) : Le a b := injects_of_subset_lCarrier h

theorem lt_le (k : Card b) (h : a ∈ b) : Le a b := sub_le (lt_sub k h)

theorem refl (a : K) : Le a a := injects_refl_lCarrier _

theorem total (x y : K) : Le x y ∨ Le y x := by
  obtain ⟨a,u,v⟩ := represent x
  obtain ⟨b,s,t⟩ := represent y
  rcases compare u s with lt|e|lt
  · exact Or.inl ((v.injects.trans_lCarrier (lt_le s lt)).trans_lCarrier t.symm_lCarrier.injects)
  · subst b
    exact Or.inl (v.injects.trans_lCarrier t.symm_lCarrier.injects)
  · exact Or.inr ((t.injects.trans_lCarrier (lt_le u lt)).trans_lCarrier v.symm_lCarrier.injects)

theorem big_mono (h : Le a b) (k : Big a) : Big b := by
  obtain ⟨f,m⟩ := h
  have : Infinite (RelationCarrier lCarrierMem a) := infinite_coe_iff.mpr k
  exact infinite_coe_iff.mp (Infinite.of_injective m.toFun m.toFun_injective)

theorem atLeastOmega (h : Card a) (k : Big a) : Sets.IsSub (omegaLCarrier : K) a := by
  rcases compare omegaLCarrier_isCardinal h with m|m|m
  · exact lt_sub h m
  · rw [m]; exact fun _ t => t
  · obtain ⟨α,rfl⟩ := exists_eq_ordinalLCarrier_of_isVonNeumannOrdinal _ h.1
    have lt := Ordinal.toZFSet_mem_toZFSet_iff.mp m
    have fin : Finite α.toZFSet := by
      rw [← mk_lt_aleph0_iff,ZFSet.cardinalMk_coe_sort,Cardinal.lift_lt_aleph0,
        Ordinal.card_toZFSet,Ordinal.card_lt_aleph0]
      exact lt
    let v : Mem (ordinalLCarrier α) → α.toZFSet := fun i => ⟨i.val.val,i.property⟩
    have iv : Function.Injective v := fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun z : α.toZFSet => z.val) eq))
    exact False.elim (k (finite_coe_iff.mp (Finite.of_injective v iv)))

theorem square (h : Big a) : Le (prod a a) a := by
  obtain ⟨k,c,w⟩ := represent a
  have q := atLeastOmega c (big_mono w.injects h)
  exact ((injects_prod_of_injects_lCarrier w.injects w.injects).trans_lCarrier
    (injects_infiniteCardinalSquare_lCarrier c q)).trans_lCarrier w.symm_lCarrier.injects

theorem union_le (h : Big c) (u : Le a c) (v : Le b c) : Le (unionK a b) c := by
  obtain ⟨k,d,w⟩ := represent c
  have q := atLeastOmega d (big_mono w.injects h)
  exact (injects_binaryUnion_lCarrier q (injects_infiniteCardinalSquare_lCarrier d q)
    (u.trans_lCarrier w.injects) (v.trans_lCarrier w.injects)).trans_lCarrier w.symm_lCarrier.injects

theorem split (h : Big x) (k : ∀ z : K, z ∈ x → z ∈ a ∨ z ∈ b) :
    Le x a ∨ Le x b := by
  have sub : Mem x ⊆ Mem a ∪ Mem b := fun {z} m => k z m
  have any := infinite_union.mp (h.mono sub)
  have incl : Le x (unionK a b) :=
    sub_le fun z m => (ContinuumFormula.mem_unionLCarrier_iff a b z).mpr (k z m)
  rcases total a b with l|l
  · have large : Big b := any.elim (big_mono l) id
    exact Or.inr (incl.trans_lCarrier (union_le large l (refl _)))
  · have large : Big a := any.elim id (big_mono l)
    exact Or.inl (incl.trans_lCarrier (union_le large (refl _) l))

end
end Inner
