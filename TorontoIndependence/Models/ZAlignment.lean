import TorontoIndependence.Models.ZEncodeHome

/-!
# Exact comparison with the original question at every universe
-/
namespace Sets
universe u

theorem alignment : Assertion ZFSet.{u} ↔
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [Toronto.TorontoSpace X],
      DiscreteTopology X := by
  constructor
  · intro h I t b c
    let e := (Code.ofType I).2
    have k := e.matches_family
    exact k.discrete.mp (h _ _ e.topo_family
      ((k.t2 e.topo_family).mpr b) ((k.toronto e.topo_family).mpr ⟨c⟩))
  · intro h X T t b c
    let e := Code.ofSet X
    let _ := e.realize t
    have k : e.Matches T := fun _ => Iff.rfl
    obtain ⟨i⟩ := (k.toronto t).mp c
    exact k.discrete.mpr (@h _ _ ((k.t2 t).mp b) i)

end Sets
