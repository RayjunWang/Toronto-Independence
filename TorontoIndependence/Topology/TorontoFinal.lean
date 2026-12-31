import Mathlib.Topology.Homeomorph.Lemmas
import TorontoIndependence.Topology.TorontoGCH
import TorontoIndependence.Topology.TorontoHS
open Set Function Topology Filter Cardinal Toronto
universe u v w

/-!
# Directed limits and the final subspace

The topological part of the argument at arbitrary limits. We use the
topology induced by a directed family of projections. The last theorem
constructs a counterexample from the listed stage data, using exactly the
Toronto class of TorontoGCH. The existence of the data by forcing is
proved in the manuscript and is not a conclusion of this file.
-/

namespace TorontoFinal
open TorontoExtension

variable {M : Type u} {I : Type v} {S : I → Type w} [∀ i, TopologicalSpace (S i)]
variable [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {p : ∀ i, M → S i} {G : ∀ i, Set (S i ≃ S i)}

def diag (p : ∀ i, M → S i) := fun x i => p i x

def Tower (p : ∀ i, M → S i) :=
  ∀ i j, i ≤ j → ∃ q : S j → S i, Continuous q ∧ ∀ x, q (p j x) = p i x

def Seen (p : ∀ i, M → S i) (G : ∀ i, Set (S i ≃ S i)) (g : M ≃ M) :=
  ∀ᶠ i in atTop, ∃ h ∈ G i, Continuous h ∧ ∀ x, p i (g x) = h (p i x)

section Limits
variable [TopologicalSpace M]

/-- Every neighborhood contains a single-stage pullback, and this holds
at all sufficiently late stages. -/
theorem eventually_factors (tw : Tower p) (top : IsInducing (diag p))
    {x : M} {U : Set M} (hu : U ∈ 𝓝 x) :
    ∀ᶠ j in atTop, ∃ W ∈ 𝓝 (p j x), p j ⁻¹' W ⊆ U := by
  rw [top.nhds_eq_comap,mem_comap] at hu
  obtain ⟨B,hb,sub⟩ := hu
  rw [nhds_pi,Filter.mem_pi] at hb
  obtain ⟨F,fin,V,hv,inc⟩ := hb
  obtain ⟨i,hi⟩ := fin.exists_le
  refine eventually_atTop.mpr ⟨i,?_⟩
  intro j le
  have ex : ∀ k : F, ∃ q : S j → S k, Continuous q ∧ ∀ y, q (p j y) = p k y :=
    fun k => tw k j ((hi k k.property).trans le)
  choose q hq eq using ex
  have := fin.to_subtype
  refine ⟨⋂ k : F, q k ⁻¹' V k,?_,?_⟩
  · refine iInter_mem.mpr fun k => (hq k).continuousAt.preimage_mem_nhds ?_
    rw [eq]
    exact hv _
  · intro y hy
    apply sub
    apply inc
    intro k hk
    change p k y ∈ V k
    rw [← eq ⟨k,hk⟩]
    exact mem_iInter.mp hy ⟨k,hk⟩

theorem limit_continuous (tw : Tower p) (top : IsInducing (diag p))
    {g : M ≃ M} (seen : Seen p G g) : Continuous g := by
  apply top.continuous_iff.mpr
  apply continuous_pi
  intro i
  obtain ⟨j,⟨h,_,hc,he⟩,le⟩ := (seen.and (eventually_ge_atTop i)).exists
  obtain ⟨q,hq,eq⟩ := tw _ _ le
  have cp : Continuous (p j) := (continuous_apply j).comp top.continuous
  apply (hq.comp (hc.comp cp)).congr
  intro x
  exact (congrArg q (he x).symm).trans (eq (g x))


/-- The tuple criterion passes to the limit. Projecting a finite set
of forbidden points can only strengthen the avoidance requested. -/
theorem limit_approx (tw : Tower p) (top : IsInducing (diag p))
    {H : Set (M ≃ M)} (seen : ∀ g ∈ H, Seen p G g)
    {J A : Type*} [Finite J] {D : Set (J → M)} {z : J → M} {c : J → A}
    (prev : ∀ᶠ i in atTop, Approx (G i) ((fun d => p i ∘ d) '' D) (p i ∘ z) c) :
    Approx H D z c := by
  intro U hu F ff K hk inc
  have act : ∀ᶠ i in atTop, ∀ g ∈ K, ∃ h ∈ G i, Continuous h ∧
      ∀ x, p i (g x) = h (p i x) :=
    (eventually_all_finite hk).mpr (fun g hg => seen g (inc hg))
  have nb : ∀ᶠ i in atTop, ∀ j, ∃ W ∈ 𝓝 (p i (z j)), p i ⁻¹' W ⊆ U j :=
    eventually_all.mpr (fun j => eventually_factors tw top (hu j))
  obtain ⟨i,⟨hi,hact⟩,hn⟩ := ((prev.and act).and nb).exists
  choose W hw sub using hn
  have := hk.to_subtype
  choose h hh using (fun g : K => hact g g.property)
  obtain ⟨_,⟨d,hd,rfl⟩,hit,ne⟩ := hi W hw (p i '' F) (ff.image _)
    (range h) (finite_range _) (range_subset_iff.mpr fun g => (hh g).1)
  refine ⟨d,hd,fun j => ⟨sub j (hit j).1,fun hx => (hit j).2 (mem_image_of_mem _ hx)⟩,?_⟩
  intro j k neq g hg he
  exact ne j k neq _ (mem_range_self (f := h) ⟨g,hg⟩)
    (((hh ⟨g,hg⟩).2.2 (d j)).symm.trans (congrArg (p i) he))

theorem closure_of_approx {D : Set (Unit → M)} {z : Unit → M}
    {H : Set (M ≃ M)} (h : Approx H D z (fun _ => ())) :
    z () ∈ closure ((fun d => d ()) '' D) := by
  refine mem_closure_iff_nhds.mpr fun U hu => ?_
  obtain ⟨d,hd,hits,_⟩ := h (fun _ => U) (fun j => by cases j; exact hu)
    ∅ finite_empty ∅ finite_empty (empty_subset _)
  exact ⟨d (), (hits ()).1, d,hd,rfl⟩


def Covers (p : ∀ i, M → S i) (G : ∀ i, Set (S i ≃ S i)) (Y : Set M) :=
  ∀ A ⊆ Y, #A = #Y → ∃ g : M ≃ M, g '' Y = A ∧ Seen p G g ∧ Seen p G g.symm

theorem homeomorphic (tw : Tower p) (top : IsInducing (diag p))
    {Y : Set M} (all : Covers p G Y) (A : Set Y) (size : #A = #Y) :
    Nonempty (A ≃ₜ Y) := by
  let B := (Subtype.val : Y → M) '' A
  have sub : B ⊆ Y := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  have sz : #B = #Y := (mk_image_eq Subtype.val_injective).trans size
  obtain ⟨g,eq,seen,seen'⟩ := all B sub sz
  let e : M ≃ₜ M := ⟨g,limit_continuous tw top seen,limit_continuous tw top seen'⟩
  let h : A ≃ₜ B := IsEmbedding.subtypeVal.homeomorphImage A
  have im : e '' Y = B := eq
  exact ⟨h.trans ((Homeomorph.setCongr im.symm).trans (e.image Y).symm)⟩

/-- The statement uses the exact same data field as the target. -/
@[instance_reducible] noncomputable def toronto (tw : Tower p) (top : IsInducing (diag p))
    {Y : Set M} (all : Covers p G Y) : TorontoSpace Y where
  toronto := fun {A} size => (homeomorphic tw top all A size).some

theorem non_discrete (tw : Tower p) (top : IsInducing (diag p))
    {Y : Set M} {x : Y} {D : Set Y} (out : x ∉ D)
    (hit : ∀ᶠ i in atTop,
      Approx (G i) ((fun d : Unit → M => p i ∘ d) ''
        ((fun y : Y => fun _ : Unit => y.val) '' D))
        (fun _ => p i x.val) (fun _ => ())) :
    ¬ DiscreteTopology Y := by
  have ca : Approx ∅ ((fun y : Y => fun _ : Unit => y.val) '' D)
      (fun _ => x.val) (fun _ => ()) :=
    limit_approx tw top (G := G) (fun _ h => h.elim) hit
  have hx : x ∈ closure D := by
    apply closure_subtype.mpr
    apply closure_mono _ (closure_of_approx ca)
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,rfl⟩
  intro hd
  rw [closure_discrete] at hx
  exact out hx

end Limits

/-- If the directed stages have the specified separation, coverage, and
one-coordinate tests, there exists a nondiscrete Hausdorff Toronto space,
with no pre-existing topology on the final ambient set assumed. -/
theorem counterexample [∀ i, T2Space (S i)] (tw : Tower p)
    (separates : Injective (diag p)) {Y : Set M} (all : Covers p G Y)
    {x : Y} {D : Set Y} (out : x ∉ D)
    (hit : ∀ᶠ i in atTop,
      Approx (G i) ((fun d : Unit → M => p i ∘ d) ''
        ((fun y : Y => fun _ : Unit => y.val) '' D))
        (fun _ => p i x.val) (fun _ => ())) :
    ∃ _ : TopologicalSpace Y, T2Space Y ∧ Nonempty (TorontoSpace Y) ∧ ¬ DiscreteTopology Y := by
  let _ : TopologicalSpace M := TopologicalSpace.induced (diag p) inferInstance
  have it : IsInducing (diag p) := IsInducing.induced _
  have : T2Space M := T2Space.of_injective_continuous separates it.continuous
  exact ⟨inferInstance,inferInstance,⟨toronto tw it all⟩,non_discrete tw it out hit⟩

end TorontoFinal
