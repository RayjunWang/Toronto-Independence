import TorontoIndependence.Forcing.TPowerNames

/-!
# Two statements on opposite sides of a generic extension

The finite product Q is fixed. A packet records tests, chosen moves,
reductions of membership names and codes for possible graphs of
sequences. The ground result gives a packet for which the indicated
requirements are dense, with every ground code included. The evaluation
result uses hits on those requirements and representation by those
codes. The change of universe is not a Lean hypothesis asserting
that a generic filter exists in the ground model.
-/
open Set Function TorontoRanks TorontoNames TorontoInitial TorontoHS Cardinal Topology Toronto
namespace TT
variable {I : Type 1}

structure Packet (I : Type 1) where
  tests : Set (Test I)
  pairs : Book I
  reductions : Registry I
  series : Series tests

namespace Packet

def Tasks (d : Packet I) (H : (Q I → Prop) → Prop) :=
  Requirements d.tests d.pairs d.reductions H ∧ Comparisons d.series H

def Includes (d : Packet I) :=
  (∀ U, ∃ A, (U,A) ∈ d.reductions) ∧ (∀ n W, W ∈ d.series n)

def Names (d : Packet I) (G : Set (Q I)) :=
  HasNames G d.reductions ∧ HasSeries G d.series

end Packet

theorem product_card (hi : ℵ₀ ≤ #I) (hr : #Rk ≤ #I) : #(Q I) = #I := by
  apply le_antisymm (conditions_le hi hr)
  let f : I → Fact I := fun i => .inl (.inr (i,Pt.root firstLimit,0),true)
  let q : I → Q I := fun i =>
    ⟨{f i},finite_singleton _,by
      intro a ha b hb
      rw [mem_singleton_iff.mp ha,mem_singleton_iff.mp hb]
      exact fun _ => rfl⟩
  apply mk_le_of_injective (f := q)
  intro i j eq
  have mem : f i ∈ (q j).facts := eq ▸ mem_singleton (f i)
  simpa [q,f] using mem

def CountableChain (I : Type 1) :=
  ∀ A : Set (Q I), (∀ p ∈ A, ∀ q ∈ A, (∃ r, p ≤ r ∧ q ≤ r) → p = q) → A.Countable

theorem countable_chain (I : Type 1) : CountableChain I := by
  intro A ac
  apply Q.ccc
  intro p hp q hq cmp
  obtain ⟨r,pr,qr,_⟩ := cmp.merge
  exact ac p hp q hq ⟨r,pr,qr⟩

/-- The ground-model theorem at the stated level of generality. -/
theorem ground_at (κ : Cardinal.{1}) (hi : ℵ₀ ≤ κ) (pow : κ ^ #Rk = κ) :
    ∃ I : Type 1, #I = κ ∧ #(Q I) = κ ∧ CountableChain I ∧
      ∃ d : Packet I, d.Includes ∧ d.Tasks DenseAbove := by
  obtain ⟨I,sz,B,h⟩ := at_cardinal κ hi pow
  obtain ⟨P,all,jobs⟩ := h.book
  obtain ⟨R,raw,reduce⟩ := register (I := I)
  have hr : #Rk ≤ κ := (cantor' _ (one_lt_aleph0.trans_le hi)).le.trans_eq pow
  have eq := product_card (hi.trans_eq sz.symm) (hr.trans_eq sz.symm)
  exact ⟨I,sz,eq.trans sz,countable_chain I,⟨B,P,R,fun _ => univ⟩,
    ⟨raw,fun _ _ => mem_univ _⟩,⟨jobs,reduce,fun _ A _ => all A⟩,h.comparisons _⟩

/-- No cardinal-arithmetic assumption. -/
theorem ground_model :
    ∃ I : Type 1, #I = 2 ^ ℵ_ 1 ∧ #(Q I) = #I ∧ CountableChain I ∧
      ∃ d : Packet I, d.Includes ∧ d.Tasks DenseAbove := by
  obtain ⟨I,sz,eq,cc,e⟩ := ground_at (2 ^ #Rk) (index_infinite.trans (cantor _).le)
    (by rw [← power_mul,mul_eq_self index_infinite])
  exact ⟨I,by rw [sz,card_index],eq.trans sz.symm,cc,e⟩

/-- The exact space, also with a clopen basis and hereditarily
separable finite powers. Apply with the old packet in the extension. -/
theorem extension_model (d : Packet I) (G : Set (Q I)) (dir : DirectedOn (· ≤ ·) G)
    (met : d.Tasks (Hits G)) (names : d.Names G) :
    ∃ _ : TopologicalSpace Rk, T2Space Rk ∧ Nonempty (TorontoSpace Rk) ∧
      ¬ DiscreteTopology Rk ∧ TopologicalSpace.IsTopologicalBasis {U : Set Rk | IsClopen U} ∧
      ∀ n : ℕ, HS (Fin n → Rk) := by
  have pattern := met.1.duties.pattern dir (met.1.all dir names.1)
  have comp := met.1.duties.compare dir met.2 names.2
  let b := table G d.tests
  let _ : TopologicalSpace Rk := TopologicalSpace.induced b inferInstance
  have top : IsInducing b := IsInducing.induced b
  refine ⟨inferInstance,T2Space.of_injective_continuous pattern.separates top.continuous,
    ⟨⟨fun {A} size => ?_⟩⟩,pattern.nondiscrete top,clopens top,comp.hs top⟩
  exact ((pattern.copies A size).choose_spec.homeo top).some

/-- Universal assertion in this universe, with the exact class data. -/
def Assertion :=
  ∀ (X : Type 1) [TopologicalSpace X] [T2Space X] [TorontoSpace X], DiscreteTopology X

theorem under_GCH (gch : ∀ c : Cardinal.{1}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) : Assertion :=
  fun X _ _ _ => Toronto.discrete_of_GCH X gch

theorem under_generic_data (d : Packet I) (G : Set (Q I)) (dir : DirectedOn (· ≤ ·) G)
    (met : d.Tasks (Hits G)) (names : d.Names G) : ¬ Assertion := by
  obtain ⟨t,h,⟨c⟩,nd,_⟩ := extension_model d G dir met names
  exact fun assertion => nd (@assertion Rk t h c)

end TT
