import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.TransferInstance

set_option autoImplicit false

namespace TorontoIndependence
open Cardinal
universe u

def IsToronto (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ Y : Set X, #↥Y = #X → Nonempty (↥Y ≃ₜ X)

def isolated (X : Type u) [TopologicalSpace X] : Set X :=
  {x | IsOpen ({x} : Set X)}

end TorontoIndependence
