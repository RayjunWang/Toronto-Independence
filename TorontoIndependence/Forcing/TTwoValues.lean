import TorontoIndependence.Forcing.TBoolPattern

/-!
# Checking the meaning of the inequalities at ordinary truth values

This is a separate verification of the topological conclusion. It does
not assume that the complete Boolean algebra of forcing is two-valued.
-/
open Set Function TorontoRanks TorontoInitial Cardinal Toronto TorontoHS Topology
namespace TT
universe v
variable {J : Type v} {M : Rk → J → Prop}

open Classical in
noncomputable def bits (M : Rk → J → Prop) : Rk → J → Bool :=
  fun a j => decide (M a j)

theorem bits_eq {a b : Rk} {i j : J} :
    bits M a i = bits M b j ↔ coin (M a i) (M b j) := by
  rw [bits,bits,decide_eq_decide]
  change _ ↔ (M a i ∧ M b j ∨ ¬ M a i ∧ ¬ M b j)
  tauto

theorem BooleanCopy.ordinary {A : Set Rk} {H : Rk → Rk → Prop}
    (h : BooleanCopy M (fun x => x ∈ A) H) (size : #A = #Rk) :
    ∃ e : Rk ≃ A, Translates (bits M) A e := by
  have unb : high (fun x => x ∈ A) := by
    rw [high,iInf_Prop_eq]
    intro b
    rw [iSup_Prop_eq]
    obtain ⟨a,ha,ba⟩ := full_unbounded size b
    exact ⟨⟨a,ba⟩,ha⟩
  have onto : ∀ b, b ∈ A ↔ ∃ a, H a b := by
    intro b
    have r := h.onto b
    rw [iSup_Prop_eq] at r
    exact ⟨fun m => And.right (r.mp ⟨unb,m⟩),fun m => And.right (r.mpr ⟨unb,m⟩)⟩
  have uniq : ∀ a b c d, H a b → H c d → (a = c ↔ b = d) := by
    intro a b c d v w
    by_contra k
    exact (h.unique a b c d k).mp ⟨v,w⟩
  have step : ∀ a, ∃ b : A, H a b.val := by
    intro a
    have ex : ⨆ b, H a b := h.total a unb
    rw [iSup_Prop_eq] at ex
    obtain ⟨b,e⟩ := ex
    exact ⟨⟨b,(onto b).mpr ⟨a,e⟩⟩,e⟩
  choose f hf using step
  have inj : Injective f := fun a c e =>
    (uniq _ _ _ _ (hf a) (hf c)).mpr (congrArg Subtype.val e)
  have sur : Surjective f := by
    intro b
    obtain ⟨a,m⟩ := (onto b.val).mp b.property
    exact ⟨a,Subtype.ext ((uniq _ _ _ _ (hf a) m).mp rfl)⟩
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,⟨?_,?_⟩⟩
  · intro i
    obtain ⟨j,e⟩ := h.forward i
    exact ⟨j,fun a => bits_eq.mpr (e _ _ (hf a))⟩
  · intro i
    obtain ⟨j,e⟩ := h.backward i
    exact ⟨j,fun a => bits_eq.mpr (e _ _ (hf a))⟩

theorem BooleanPattern.ordinary (h : BooleanPattern M) : Pattern (bits M) := by
  constructor
  · intro a b e
    by_contra ne
    have k := h.separates a b ne
    rw [iSup_Prop_eq] at k
    obtain ⟨i,bad⟩ := k True.intro
    exact bad (bits_eq.mp (congrFun e i))
  · intro F fin
    have k := h.accumulates F fin
    simp only [iSup_Prop_eq,iInf_Prop_eq] at k
    obtain ⟨a,eq⟩ := k True.intro
    exact ⟨a,a.property,fun i m => bits_eq.mpr (eq ⟨i,m⟩)⟩
  · intro A size
    obtain ⟨H,ok⟩ := h.copies (fun a => a ∈ A)
    exact ok.ordinary size

theorem BooleanPattern.ordinary_compare (h : BooleanPattern M) : Compares (bits M) := by
  intro n x F
  have k := h.compares n (fun a y => y = (x a,F a))
  simp only [iSup_Prop_eq,iInf_Prop_eq] at k
  obtain ⟨a,c,y,z,⟨ey,ez⟩,e⟩ := k (fun a => ⟨_,rfl⟩)
  subst y z
  simp only [coincides,iInf_Prop_eq] at e
  exact ⟨a,c,c.property,fun j i m => bits_eq.mpr (e j ⟨i,m⟩)⟩

theorem BooleanPattern.topology (h : BooleanPattern M) :
    ∃ _ : TopologicalSpace Rk, T2Space Rk ∧ Nonempty (TorontoSpace Rk) ∧
      ¬ DiscreteTopology Rk ∧ TopologicalSpace.IsTopologicalBasis {U : Set Rk | IsClopen U} ∧
      ∀ n : ℕ, HS (Fin n → Rk) := by
  let _ : TopologicalSpace Rk := TopologicalSpace.induced (bits M) inferInstance
  have top : IsInducing (bits M) := IsInducing.induced _
  refine ⟨inferInstance,T2Space.of_injective_continuous h.ordinary.separates top.continuous,
    ⟨⟨fun {A} size => ?_⟩⟩,h.ordinary.nondiscrete top,clopens top,h.ordinary_compare.hs top⟩
  exact ((h.ordinary.copies A size).choose_spec.homeo top).some

end TT
