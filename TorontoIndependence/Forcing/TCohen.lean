import TorontoIndependence.Forcing.TComponents

/-!
# Identification of the forcing

Bits K consists of finite graphs of partial functions from K to Bool.
The isomorphism below uses dense suborders, with the information order
on both sides.
-/
open Set Function Cardinal TorontoRanks TorontoNames TorontoInitial TorontoExtension
namespace TT.Tree
universe u
variable {A B : Type u}

def shift (e : A ≃ B) (p : Bits A) : Bits B where
  data := {z | (e.symm z.1,z.2) ∈ p.data}
  fin := p.fin.preimage (f := fun z : B × Bool => (e.symm z.1,z.2)) (by
    intro a _ b _ h
    exact Prod.ext (e.symm.injective (congrArg Prod.fst h)) (congrArg (fun z : A × Bool => z.2) h))
  fits := by
    intro i h j m k
    exact p.fits h m (congrArg e.symm k)

theorem unshift (e : A ≃ B) (p : Bits A) : shift e.symm (shift e p) = p := by
  apply FiniteData.ext
  ext z
  simp [shift]

def reindex (e : A ≃ B) : Bits A ≃o Bits B where
  toFun := shift e
  invFun := shift e.symm
  left_inv := unshift e
  right_inv := unshift e.symm
  map_rel_iff' := by
    intro p q
    constructor
    · intro k
      conv_lhs => rw [← unshift e p]
      conv_rhs => rw [← unshift e q]
      exact fun _ h => k h
    · exact fun k _ h => k h

theorem DenseIso.change {P R S : Type u} [PartialOrder P] [PartialOrder R] [PartialOrder S]
    (h : DenseIso P R) (e : R ≃o S) : DenseIso P S := by
  obtain ⟨U,V,du,dv,⟨g⟩⟩ := h
  let W := e '' V
  have dense : ∀ p, ∃ q ∈ W, p ≤ q := by
    intro p
    obtain ⟨q,m,hq⟩ := dv (e.symm p)
    exact ⟨e q,mem_image_of_mem _ m,by simpa using e.monotone hq⟩
  let f : V → W := fun x => ⟨e x.val,mem_image_of_mem _ x.property⟩
  have inj : Injective f := fun _ _ k =>
    Subtype.ext (e.injective (congrArg Subtype.val k))
  have sur : Surjective f := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let a : V ≃o W := ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun {_ _} => e.map_rel_iff⟩
  exact ⟨U,W,du,dense,⟨g.trans a⟩⟩

variable {I : Type 1}

theorem coordinates (hi : ℵ₀ ≤ #I) (hr : #Rk ≤ #I) :
    Nonempty ((BKey I ⊕ JKey I × ℕ) ≃ (I × ℕ)) := by
  apply Cardinal.eq.mp
  have size : #(I × ℕ) = #I := by
    simp only [mk_prod,mk_nat,lift_aleph0,lift_uzero]
    exact mul_eq_left hi hi aleph0_ne_zero
  rw [size]
  refine le_antisymm ?_ ?_
  · have hp := points_le hi hr
    simp only [BKey,JKey,Block,Code,mk_sum,mk_prod,mk_option,mk_nat,
      lift_id,lift_uzero,lift_aleph0,add_one_eq hi]
    repeat' first | assumption | rfl | apply mul_le_of_le hi | apply add_le_of_le hi
  · let f : I → BKey I ⊕ JKey I × ℕ := fun i => .inr ((i,firstLimit,none),0)
    apply mk_le_of_injective (f := f)
    intro i j e
    simpa [f] using e

theorem cohen (hi : ℵ₀ ≤ #I) (hr : #Rk ≤ #I) : DenseIso (Q I) (Bits (I × ℕ)) := by
  obtain ⟨e⟩ := coordinates hi hr
  exact (product_iso I).change (reindex e)

end TT.Tree

namespace TT
open Tree

theorem cohen_at (κ : Cardinal.{1}) (hi : ℵ₀ ≤ κ) (pow : κ ^ #Rk = κ) :
    ∃ I : Type 1, #I = κ ∧ #(Q I) = κ ∧ CountableChain I ∧
      DenseIso (Q I) (Bits (I × ℕ)) ∧ ∃ d : Packet I, d.Includes ∧ d.Tasks DenseAbove := by
  obtain ⟨I,sz,eq,cc,done⟩ := ground_at κ hi pow
  have hr : #Rk ≤ κ := (cantor' _ (one_lt_aleph0.trans_le hi)).le.trans_eq pow
  exact ⟨I,sz,eq,cc,cohen (hi.trans_eq sz.symm) (hr.trans_eq sz.symm),done⟩

/-- The form needing no assumptions at all on cardinal arithmetic. -/
theorem cohen_ground :
    ∃ I : Type 1, #I = 2 ^ ℵ_ 1 ∧ #(Q I) = #I ∧ CountableChain I ∧
      DenseIso (Q I) (Bits (I × ℕ)) ∧ ∃ d : Packet I, d.Includes ∧ d.Tasks DenseAbove := by
  obtain ⟨I,sz,eq,cc,e⟩ := cohen_at (2 ^ #Rk) (index_infinite.trans (cantor _).le)
    (by rw [← power_mul,mul_eq_self index_infinite])
  exact ⟨I,by rw [sz,card_index],eq.trans sz.symm,cc,e⟩

end TT
