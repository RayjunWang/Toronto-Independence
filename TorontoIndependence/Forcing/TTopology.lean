import TorontoIndependence.Forcing.TDuties

/-!
# The exact topological implication

The coordinates are indexed by J. Pointwise coincidences with
coordinates on the other side suffice in both directions. No topology on
the countable ordinals is assumed. The conclusion uses Toronto.TorontoSpace
with the field in the supplied problem.
-/
open Set Function TorontoRanks TorontoNames TorontoInitial Cardinal Topology Filter Toronto
namespace TT
universe u

variable {J : Type u} {b : Rk → J → Bool} {A : Set Rk}

/-- Pullbacks of individual coordinates in each direction. -/
structure Translates (b : Rk → J → Bool) (A : Set Rk) (e : Rk ≃ A) : Prop where
  forward : ∀ i, ∃ j, ∀ a, b (e a).val i = b a j
  backward : ∀ i, ∃ j, ∀ a, b a i = b (e a).val j

structure Pattern (b : Rk → J → Bool) : Prop where
  separates : Injective b
  accumulates : ∀ F : Set J, F.Finite → ∃ a < firstLimit, ∀ i ∈ F, b a i = b firstLimit i
  copies : ∀ A : Set Rk, #A = #Rk → ∃ e : Rk ≃ A, Translates b A e

section
variable [TopologicalSpace Rk]

theorem Translates.homeo {e : Rk ≃ A} (tr : Translates b A e) (top : IsInducing b) :
    Nonempty (A ≃ₜ Rk) := by
  have cont : Continuous e := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply top.continuous_iff.mpr
    apply continuous_pi
    intro i
    obtain ⟨j,hj⟩ := tr.forward i
    exact ((continuous_apply j).comp top.continuous).congr (fun a => (hj a).symm)
  have inv : Continuous e.symm := by
    apply top.continuous_iff.mpr
    apply continuous_pi
    intro i
    obtain ⟨j,hj⟩ := tr.backward i
    apply ((continuous_apply j).comp (top.continuous.comp continuous_subtype_val)).congr
    intro a
    change b a.val j = b (e.symm a) i
    rw [hj,e.apply_symm_apply]
  exact ⟨(⟨e,cont,inv⟩ : Rk ≃ₜ A).symm⟩

theorem Pattern.nondiscrete (h : Pattern b) (top : IsInducing b) : ¬ DiscreteTopology Rk := by
  intro d
  have nh : ({firstLimit} : Set Rk) ∈ 𝓝 firstLimit :=
    (isOpen_discrete _).mem_nhds (mem_singleton _)
  rw [top.nhds_eq_comap,mem_comap] at nh
  obtain ⟨U,hu,inc⟩ := nh
  rw [nhds_pi,Filter.mem_pi] at hu
  obtain ⟨F,fin,V,hv,sub⟩ := hu
  obtain ⟨a,lt,eq⟩ := h.accumulates F fin
  apply lt.ne
  apply mem_singleton_iff.mp
  apply inc
  apply sub
  intro i hi
  change b a i ∈ V i
  rw [eq i hi]
  exact mem_of_mem_nhds (hv _)

end

theorem Pattern.result (h : Pattern b) :
    ∃ _ : TopologicalSpace Rk, T2Space Rk ∧ Nonempty (TorontoSpace Rk) ∧
      ¬ DiscreteTopology Rk := by
  let _ : TopologicalSpace Rk := TopologicalSpace.induced b inferInstance
  have top : IsInducing b := IsInducing.induced b
  refine ⟨inferInstance,T2Space.of_injective_continuous h.separates top.continuous,
    ⟨⟨fun {A} size => ?_⟩⟩,h.nondiscrete top⟩
  exact ((h.copies A size).choose_spec.homeo top).some

end TT
