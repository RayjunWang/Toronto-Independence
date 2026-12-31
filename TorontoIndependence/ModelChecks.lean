import TorontoIndependence.Models.PExternal
import TorontoIndependence.TopologyChecks

set_option autoImplicit false
namespace TorontoIndependence
open FirstOrder Language

theorem model_without_example :
    (Theory.ZFC ∪ {existence.not}).IsSatisfiable := by
  obtain ⟨M,r,z,h⟩ := Sets.toronto_positive_model
  let : Language.setTheory.Structure M := setTheoryStructure (fun x y : M => x ∈ y)
  have : Nonempty M := z.inhabited
  have : M ⊨ Theory.ZFC ∪ {existence.not} :=
    Theory.model_union_iff.mpr ⟨Crosscheck.zfc z, Theory.model_singleton_iff.mpr
      ((Sentence.realize_not M).mpr (fun he => (Code.interpretation M).mp he h))⟩
  exact Theory.Model.isSatisfiable M

theorem model_with_example :
    (Theory.ZFC ∪ {existence}).IsSatisfiable := by
  obtain ⟨M,r,z,h⟩ := Sets.toronto_countermodel
  let : Language.setTheory.Structure M := setTheoryStructure (fun x y : M => x ∈ y)
  have : Nonempty M := z.inhabited
  have : M ⊨ Theory.ZFC ∪ {existence} :=
    Theory.model_union_iff.mpr ⟨Crosscheck.zfc z, Theory.model_singleton_iff.mpr
      ((Code.interpretation M).mpr h)⟩
  exact Theory.Model.isSatisfiable M

theorem independence :
    ¬ (Theory.ZFC ⊨ᵇ existence) ∧ ¬ (Theory.ZFC ⊨ᵇ existence.not) := by
  refine ⟨fun h => (Theory.models_iff_not_satisfiable existence).mp h model_without_example, ?_⟩
  obtain ⟨M⟩ := model_with_example
  have h : M ⊨ Theory.ZFC ∪ {existence} := inferInstance
  obtain ⟨z,w⟩ := Theory.model_union_iff.mp h
  intro k
  exact (Sentence.realize_not M).mp (k.realize_sentence M) (Theory.model_singleton_iff.mp w)

end TorontoIndependence
