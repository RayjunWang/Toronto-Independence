import TorontoIndependence.Statement.Topology

set_option autoImplicit false

namespace TorontoIndependence
universe u

theorem toronto_of_discrete (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    IsToronto X := by
  intro Y h
  obtain ⟨e⟩ := Cardinal.eq.mp h
  exact ⟨⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩⟩

theorem unrestricted_existence :
    ∃ (X : Type u) (_t : TopologicalSpace X), T2Space X ∧ IsToronto X := by
  let X := ULift.{u} ℕ
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  exact ⟨X, inferInstance, inferInstance, toronto_of_discrete X⟩

end TorontoIndependence
