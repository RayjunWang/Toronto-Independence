import TorontoIndependence.Statement.ReadSentence
set_option autoImplicit false
namespace TorontoIndependence
open FirstOrder Language Cardinal
universe u

@[instance_reducible] private noncomputable def chooseToronto {X : Type u} [TopologicalSpace X]
    (hT : IsToronto X) : Toronto.TorontoSpace X :=
  ⟨fun {Y} h => Classical.choice (hT Y h)⟩

theorem cardinal_obstruction (X : Type u) [TopologicalSpace X] [T2Space X]
    (hT : IsToronto X) (hN : ¬ DiscreteTopology X) :
    Dense (isolated X) ∧ ℵ₀ ≤ #↥(isolated X) ∧ #↥(isolated X) < #X ∧
      (2 : Cardinal.{u}) ^ #X = 2 ^ #↥(isolated X) := by
  let : Toronto.TorontoSpace X := chooseToronto hT
  rcases finite_or_infinite X with h | h
  · exact (hN (by infer_instance)).elim
  · have : Infinite (Toronto.isoPts X) := Toronto.infinite_iso X
    exact ⟨Toronto.dense_iso X, aleph0_le_mk (Toronto.isoPts X), Toronto.small_iso X hN,
      le_antisymm (Toronto.bound X hN) (power_le_power_left two_ne_zero (mk_set_le (Toronto.isoPts X)))⟩

theorem discrete_of_gch
    (gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ)
    (X : Type u) [TopologicalSpace X] [T2Space X] (hT : IsToronto X) :
    DiscreteTopology X := by
  let : Toronto.TorontoSpace X := chooseToronto hT
  exact Toronto.discrete_of_GCH X gch

theorem existence_iff :
    (letI : Language.setTheory.Structure ZFSet.{u} :=
        setTheoryStructure (fun x y : ZFSet.{u} => x ∈ y)
     ZFSet.{u} ⊨ existence) ↔
    ∃ (X : Type u) (_t : TopologicalSpace X),
      T2Space X ∧ IsToronto X ∧ ¬ DiscreteTopology X := by
  apply (Code.interpretation ZFSet.{u}).trans
  rw [Sets.alignment]
  constructor
  · intro h
    by_contra hx
    apply h
    intro X t t2 tp
    by_contra hd
    exact hx ⟨X, t, t2, fun Y e => ⟨tp.toronto e⟩, hd⟩
  · rintro ⟨X,t,h2,hT,hd⟩ h
    exact hd (@h X t h2 (chooseToronto hT))

end TorontoIndependence
