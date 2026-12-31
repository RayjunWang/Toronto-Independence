import TorontoIndependence.Topology.TorontoRanks
import TorontoIndependence.Topology.TorontoCopy
import Mathlib.Topology.Constructions
open Filter Set Topology TorontoExtension TorontoRanks TorontoCopy
open scoped Ordinal
universe u v w r

/-!
# Hereditary separability and the two successor-stage comparisons

The proofs are deterministic. We index rows in increasing order by the
countable ordinals. They may already have been thinned and relabelled.
The stages of forcing that decide the rows are not formalized.
-/

namespace TorontoHS

theorem small (a : Rk) : Countable (Iio a) := by
  have h : Countable (Iio (a.val : O)) := by
    rw [← Cardinal.mk_le_aleph0_iff,Cardinal.mk_Iio_ordinal,Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp a.2)
  exact Set.countable_coe_iff.mpr ((Set.countable_coe_iff.mp h).preimage
    (Subtype.val_injective (p := fun x => x ∈ Rk)))

variable {X : Type u} {A : Type v} {J : Type w} {L : Type r} [TopologicalSpace X]

def HS (X : Type*) [TopologicalSpace X] :=
  ∀ Y : Set X, ∃ D : Set X, D ⊆ Y ∧ D.Countable ∧ Y ⊆ closure D

def LeftSeq (f : Rk → X) := ∀ a, ∃ U ∈ 𝓝 (f a), ∀ i < a, f i ∉ U

theorem HS.spread (hs : HS X) (Y : Set X)
    (dis : ∀ a ∈ Y, ∃ U ∈ 𝓝 a, ∀ x ∈ U, x ∈ Y → x = a) : Y.Countable := by
  obtain ⟨D,sub,ct,dense⟩ := hs Y
  apply ct.mono
  intro a ha
  obtain ⟨U,hu,iso⟩ := dis a ha
  obtain ⟨x,hx,hd⟩ := mem_closure_iff_nhds.mp (dense ha) U hu
  exact (iso x hx (sub hd)) ▸ hd

/-- Hereditary separability gives countable dense sets of indices even
when the function listing the subspace is not injective. -/
theorem HS.indices (hs : HS X) (f : A → X) (S : Set A) :
    ∃ T : Set A, T ⊆ S ∧ T.Countable ∧
      ∀ i ∈ S, ∀ U ∈ 𝓝 (f i), ∃ j ∈ T, f j ∈ U := by
  obtain ⟨D,sub,ct,dense⟩ := hs (f '' S)
  have := ct.to_subtype
  have choices : ∀ x : D, ∃ j ∈ S, f j = x.val := fun x => sub x.property
  choose g hg he using choices
  refine ⟨range g,range_subset_iff.mpr hg,countable_range _,?_⟩
  intro i hi U hu
  obtain ⟨x,hx,hd⟩ := mem_closure_iff_nhds.mp (dense (mem_image_of_mem f hi)) U hu
  exact ⟨g ⟨x,hd⟩,mem_range_self _,(he ⟨x,hd⟩).symm ▸ hx⟩

theorem HS.no_left (hs : HS X) (f : Rk → X) : ¬ LeftSeq f := by
  intro h
  obtain ⟨T,_,ct,dense⟩ := hs.indices f univ
  obtain ⟨a,late⟩ := bound ct id
  obtain ⟨U,hu,miss⟩ := h a
  obtain ⟨i,hi,hit⟩ := dense a (mem_univ _) U hu
  exact miss _ (late i hi) hit

theorem of_no_left (h : ∀ f : Rk → X, ¬ LeftSeq f) : HS X := by
  classical
  intro Y
  by_contra fail
  let mems := fun (a : Rk) (f : ∀ i, i < a → X) =>
    Y ∩ range (fun i : Iio a => f i i.property)
  have pick : ∀ (a : Rk) (f : ∀ i, i < a → X),
      ∃ x ∈ Y, x ∉ closure (mems a f) := by
    intro a f
    have := small a
    by_contra! bad
    exact fail ⟨mems a f,inter_subset_left,(countable_range _).mono inter_subset_right,bad⟩
  choose F good using pick
  let x := wellFounded_lt.fix (C := fun _ : Rk => X) F
  have ok : ∀ a, x a ∈ Y ∧ x a ∉ closure (mems a (fun i _ => x i)) := by
    intro a
    have eq : x a = F a (fun i _ => x i) := wellFounded_lt.fix_eq _ _
    rw [eq]
    exact good _ _
  apply h x
  intro a
  refine ⟨_,isClosed_closure.isOpen_compl.mem_nhds (ok a).2,?_⟩
  intro i hi miss
  exact miss (subset_closure ⟨(ok i).1,⟨⟨i,hi⟩,rfl⟩⟩)


/-- There is a row with infinitely many earlier rows in every neighborhood.
No injectivity assumption about f is needed. -/
theorem HS.many_earlier (hs : HS X) (f : Rk → X) :
    ∃ a : Rk, ∀ U ∈ 𝓝 (f a), {i | i < a ∧ f i ∈ U}.Infinite := by
  classical
  have step : ∀ i : Rk, ∃ j, i < j ∧
      ∀ k > i, ∀ U ∈ 𝓝 (f k), ∃ t, i < t ∧ t < j ∧ f t ∈ U := by
    intro i
    obtain ⟨T,sub,ct,dense⟩ := hs.indices f (Ioi i)
    obtain ⟨j,hj⟩ := bound (ct.insert i) id
    refine ⟨j,hj _ (mem_insert _ _),?_⟩
    intro k lt U hu
    obtain ⟨t,ht,hit⟩ := dense k lt U hu
    exact ⟨t,sub ht,hj _ (Or.inr ht),hit⟩
  choose g hg using step
  let s := fun n : ℕ => g^[n] (⟨0,Ordinal.omega_pos _⟩ : Rk)
  have up : ∀ n, s (n+1) = g (s n) := fun _ => Function.iterate_succ_apply' _ _ _
  obtain ⟨a,ha⟩ := bound (countable_range s) id
  have late : ∀ n, s n < a := fun n => ha _ (mem_range_self n)
  refine ⟨a,?_⟩
  intro U hu
  have good : ∀ n, ∃ i, s n < i ∧ i < s (n+1) ∧ f i ∈ U := by
    intro n
    rw [up]
    exact (hg _).2 _ (late n) _ hu
  choose t ht using good
  have inc : StrictMono t := strictMono_nat_of_lt_succ
    (fun n => (ht n).2.1.trans (ht (n+1)).1)
  apply (infinite_range_of_injective inc.injective).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨(ht n).2.1.trans (late _),(ht n).2.2⟩

theorem many_tuples [Finite J] (hs : HS (J → X)) (f : Rk → J → X) :
    ∃ a : Rk, ∀ U : J → Set X, (∀ j, U j ∈ 𝓝 (f a j)) →
      ∀ F : Set Rk, F.Finite → ∃ i < a, i ∉ F ∧ ∀ j, f i j ∈ U j := by
  obtain ⟨a,ha⟩ := hs.many_earlier f
  refine ⟨a,?_⟩
  intro U hu F ff
  have nb : (univ.pi U) ∈ 𝓝 (f a) := by
    rw [nhds_pi]
    exact pi_mem_pi finite_univ (fun j _ => hu j)
  obtain ⟨i,⟨hi,mem⟩,ok⟩ := (ha _ nb).exists_notMem_finite ff
  exact ⟨i,hi,ok,fun j => mem j (mem_univ _)⟩


section Comparisons
variable [Finite J] [T2Space X]

/-- Given the thinned arrays from the bit step, there is one later index
for which *every* admissible finite test has a compatible earlier witness.
The transformations used by the earlier index are irrelevant. -/
theorem copy_comparison (hs : HS (J → X)) (x : Rk → J → X × L)
    (p : Rk → Bits (X × L)) (good : ∀ a, Good (p a))
    (compatible : ∀ a b, b < a → Good (p a ∪ p b))
    (pat : ∀ j, (∀ b a, x b j = x a j) ∨ Function.Injective (fun b => x b j))
    (labs : ∀ a b i j, (x b i).2 = (x b j).2 → (x a i).2 = (x a j).2)
    (marks : ∀ a b u n v, (u,n,v) ∈ p b → ∃ j, x b j = u ∧ (x a j,n,v) ∈ p a) :
    ∃ a : Rk, ∀ K : Set (X ≃ X), K.Finite → Equiv.refl X ∈ K →
      (∀ h ∈ K, Continuous h) → ∀ N : Set ℕ, N.Finite →
      ∀ B, Ext (p a) B → ∀ U : J → Set X, (∀ j, U j ∈ 𝓝 (x a j).1) →
      ∃ b < a, (∀ j, (x b j).1 ∈ U j) ∧
        ∃ r : Bits (X × L), Good r ∧ p a ∪ p b ⊆ r ∧ ∀ j, ∀ h ∈ K, ∀ n ∈ N,
          (act h (x b j),n,B (act h (x a j)) n) ∈ r := by
  obtain ⟨a,near⟩ := many_tuples hs (fun i j => (x i j).1)
  refine ⟨a,?_⟩
  intro K hk id hc N fn B hb U hu
  obtain ⟨W,hw,ok⟩ := marked_copy hk id hc (x a) fn hb U hu
  have row : ∀ j, (∀ i, x i j = x a j) ∨ Function.Injective (fun i => x i j) :=
    fun j => (pat j).imp_left fun eq i => eq i a
  obtain ⟨F,ff,av⟩ := cross_hits hk (good a).fin x (x a) row
  obtain ⟨b,lt,miss,hit⟩ := near W hw F ff
  exact ⟨b,lt,ok _ _ (compatible a b lt) hit (labs a b) (marks a b) (av b miss)⟩


/-- The second comparison uses rows containing the marked endpoints of
finite partial bijections. Every reference path from any marked point can
be followed from the corresponding earlier point in the same extension. -/
theorem matching_comparison (hs : HS (J → X)) (x : Rk → J → X)
    {s t : X → Code Rk L} (src : Side s) (dst : Side t)
    (p : Rk → Reln X) (good : ∀ a, Valid (matched s t) (p a))
    (compatible : ∀ a b, b < a → Valid (matched s t) (p a ∪ p b))
    (marks : ∀ a b, ∀ {d u v}, Edge (p b) d u v →
      ∃ i j, x b i = u ∧ x b j = v ∧ Edge (p a) d (x a i) (x a j)) :
    ∃ a : Rk, ∀ K : Set (X ≃ X), K.Finite → (∀ h ∈ K, Continuous h) →
      ∀ U : X → Set X, (∀ y, U y ∈ 𝓝 y) → ∀ n : ℕ, ∃ b < a,
      ∃ r : Reln X, Valid (matched s t) r ∧ p a ∪ p b ⊆ r ∧
        ∀ j (w : List (Letter X)) (y : X), w.length ≤ n → Run K (p a) (x a j) w y →
          ∃ v, Run K r (x b j) w v ∧ v ∈ U y := by
  obtain ⟨a,near⟩ := many_tuples hs x
  refine ⟨a,?_⟩
  intro K hk hc U hu n
  obtain ⟨W,hw,ok⟩ := marked_extension hk hc (good a) (supply src dst (good a).legal)
    (finite_range (x a)) U hu n
  obtain ⟨b,lt,_,hit⟩ := near (fun j => W (x a j))
    (fun j => hw _ (Or.inl (mem_range_self j))) ∅ finite_empty
  have close : ∀ {d u v}, Edge (p a ∪ p b) d u v →
      ∃ i j, Edge (p a) d i j ∧ u ∈ W i ∧ v ∈ W j := by
    intro d u v e
    rcases (show Edge (p a) d u v ∨ Edge (p b) d u v from e) with e | e
    · exact ⟨u,v,e,mem_of_mem_nhds (hw _ (Or.inr e.start)),
        mem_of_mem_nhds (hw _ (Or.inr e.rev.start))⟩
    · obtain ⟨i,j,rfl,rfl,edge⟩ := marks a b e
      exact ⟨_,_,edge,hit i,hit j⟩
  let start := fun j => Seed.mk () (x a j) (x b j)
  have cl : ∀ d ∈ range start, d.row ∈ W d.goal := by
    rintro _ ⟨j,rfl⟩
    exact hit j
  obtain ⟨r,hr,sub,R,_,run⟩ := ok _ (compatible a b lt) subset_union_left close
    _ (finite_range start) cl
  refine ⟨b,lt,r,hr,sub,?_⟩
  intro j w y len path
  obtain ⟨v,walk,mem,_⟩ := run (start j) (mem_range_self j) w y len path
  exact ⟨v,walk,mem⟩

end Comparisons
end TorontoHS
