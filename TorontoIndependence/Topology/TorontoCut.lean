import TorontoIndependence.Topology.TorontoFinal
import TorontoIndependence.Topology.TorontoLimit
import TorontoIndependence.Topology.TorontoThinning
open Function Cardinal Set Topology Filter TorontoHS TorontoExtension
open TorontoFinal TorontoLimit
open scoped Ordinal
universe u v w z

/-!
# Hereditary separability at a limit of cofinality aleph-one

Work in the extension at the limit. Index the earlier cofinal stages by
the countable ordinals. The data beyond these indices may be defined
arbitrarily. We construct the uniform density bounds, take a cut closed
under them and the support bounds, factor every test at the cut, and
derive the approximation property there.

The support bounds also control decisions about earlier rows. That is
how the manuscript ensures that the set of earlier rows belongs to the
model at the cut. We keep this model-membership step separate.
-/
namespace TorontoCut

variable {X : Type u} {S : O → Type v} [∀ i, TopologicalSpace (S i)]
variable {J : Type w} {L : Type z} {P : ∀ i, X → S i}
variable {lab : X → O → L} {o : L} {t : O → J → X}

def Tests (P : ∀ i, X → S i) (J : Type w) (i : O) : Set (Set (J → X)) :=
  {V | ∃ U : Set (J → S i), IsOpen U ∧ V = (fun x => P i ∘ x) ⁻¹' U}

abbrev Colors (J : Type w) := J → J → Prop

def part (lab : X → O → L) (e : O) (x : J → X) : Colors J :=
  fun a b => ∀ r ≥ e, lab (x a) r = lab (x b) r

theorem label_eq {e : O} {x : J → X} {a b : J} :
    part lab e x a = part lab e x b ↔ ∀ r ≥ e, lab (x a) r = lab (x b) r := by
  constructor
  · intro h
    show part lab e x a b
    rw [h]
    exact fun _ _ => rfl
  · intro h
    funext j
    apply propext
    exact ⟨fun k r hr => (h r hr).symm.trans (k r hr),
      fun k r hr => (h r hr).trans (k r hr)⟩

theorem eligible (lab : X → O → L) (e : O) (x : J → X) :
    Eligible lab (part lab e x) e x := by
  intro a b ne
  by_contra! he
  exact ne (label_eq.mpr he)

theorem bound_set {A : Set O} (ct : A.Countable) (low : ∀ a ∈ A, a < ω₁) :
    ∃ b : O, b < ω₁ ∧ ∀ a ∈ A, a < b := by
  have := ct.to_subtype
  let f := fun i : A => Order.succ i.val
  refine ⟨⨆ i, f i,Ordinal.iSup_lt_omega_one
    (fun i => (isSuccLimit_omega _).succ_lt (low _ i.2)),?_⟩
  intro a ha
  exact (Order.lt_succ a).trans_le (Ordinal.le_iSup f ⟨a,ha⟩)

theorem one_bound (lab : X → O → L) (t : O → J → X) (P : ∀ i, X → S i)
    (i η : O) (hs : HS (J → S i)) (c : Colors J) :
    ∃ b : O, b < ω₁ ∧ ∀ V ∈ Tests P J i, ∀ j < ω₁, η < j →
      Eligible lab c i (t j) → t j ∈ V →
      ∃ ξ, η < ξ ∧ ξ < b ∧ Eligible lab c i (t ξ) ∧ t ξ ∈ V := by
  let A := {ξ : O | η < ξ ∧ ξ < ω₁ ∧ Eligible lab c i (t ξ)}
  obtain ⟨B,sub,ct,dense⟩ := hs.indices (fun ξ => P i ∘ t ξ) A
  obtain ⟨b,hb,hi⟩ := bound_set ct (fun a ha => (sub ha).2.1)
  refine ⟨b,hb,?_⟩
  rintro _ ⟨U,ho,rfl⟩ j hj lt ok hit
  obtain ⟨ξ,hξ,mem⟩ := dense j ⟨lt,hj,ok⟩ U (ho.mem_nhds hit)
  exact ⟨ξ,(sub hξ).1,hi _ hξ,(sub hξ).2.2,mem⟩

variable [Finite J]

theorem uniform (lab : X → O → L) (t : O → J → X) (P : ∀ i, X → S i)
    (hs : ∀ i < ω₁, HS (J → S i)) (b : O → O) (smallb : ∀ i < ω₁, b i < ω₁) :
    ∃ f : O → O → O, (∀ i < ω₁, ∀ η < ω₁, f i η < ω₁ ∧ b i ≤ f i η) ∧
      ∀ c : Colors J, DenseBound (Tests P J) lab t c f := by
  classical
  have ex : ∀ i η : O, ∃ r : O, i < ω₁ → (r < ω₁ ∧ b i ≤ r) ∧
      ∀ c : Colors J, ∀ V ∈ Tests P J i, ∀ j < ω₁, η < j →
        Eligible lab c i (t j) → t j ∈ V →
        ∃ ξ, η < ξ ∧ ξ < r ∧ Eligible lab c i (t ξ) ∧ t ξ ∈ V := by
    intro i η
    by_cases hi : i < ω₁
    · choose u hu ok using one_bound lab t P i η (hs i hi)
      refine ⟨max (b i) (⨆ c, u c),fun _ =>
        ⟨⟨max_lt (smallb i hi) (Ordinal.iSup_lt_omega_one hu),le_max_left _ _⟩,?_⟩⟩
      intro c V hV j hj lt good hit
      obtain ⟨x,hx,low,el,mem⟩ := ok c V hV j hj lt good hit
      exact ⟨x,hx,low.trans_le ((Ordinal.le_iSup u c).trans (le_max_right _ _)),el,mem⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose f hf using ex
  exact ⟨f,fun i hi η _ => (hf i η hi).1,fun c i hi η _ => (hf i η hi).2 c⟩


def Supported (lab : X → O → L) (o : L) (e : O) (x : X) :=
  ∀ r ≥ e, lab x r = o

/-- At a limit along the cofinal sequence, the topology comes from the
earlier projections. Each group element fixes all labels above some
earlier stage. The projections retain all points with support below e. -/
structure AtCut (P : ∀ i, X → S i) (lab : X → O → L) (o : L) (e : O)
    (H : Set (S e ≃ S e)) where
  q : ∀ i : Iio e, S e → S i.val
  tower : Tower q
  induced : IsInducing (diag q)
  projects : ∀ (i : Iio e) x, q i (P e x) = P i.val x
  retains : InjOn (P e) {x | Supported lab o e x}
  fixed : ∀ g ∈ H, ∃ i < e, ∀ x y, Supported lab o e x → Supported lab o e y →
      g (P e x) = P e y → ∀ r ≥ i, lab x r = lab y r

theorem factors {e : O} (he : 0 < e) {H : Set (S e ≃ S e)}
    (data : AtCut P lab o e H)
    (short : ∀ ξ < e, ∀ j, Supported lab o e (t ξ j)) :
    Factors e (Tests P J) lab t (fun ξ => P e ∘ t ξ) H := by
  have : Nonempty (Iio e) := ⟨⟨0,he⟩⟩
  intro W hw G fg gh
  have fixed : ∀ᶠ i : Iio e in atTop, ∀ g ∈ G, ∀ x y,
      Supported lab o e x → Supported lab o e y → g (P e x) = P e y →
      ∀ r ≥ i.val, lab x r = lab y r := by
    apply (eventually_all_finite fg).mpr
    intro g hg
    obtain ⟨a,ha,ok⟩ := data.fixed _ (gh hg)
    exact (eventually_ge_atTop (⟨a,ha⟩ : Iio e)).mono fun i hi x y hx hy heq r hr =>
      ok x y hx hy heq r (le_trans hi hr)
  have nb : ∀ᶠ i : Iio e in atTop, ∀ j, ∃ U ∈ 𝓝 (data.q i (P e (t e j))),
      data.q i ⁻¹' U ⊆ W j :=
    eventually_all.mpr fun j => eventually_factors data.tower data.induced (hw j)
  obtain ⟨i,fi,nb'⟩ := (fixed.and nb).exists
  choose U hu sub using nb'
  choose V hv ho mem using fun j => mem_nhds_iff.mp (hu j)
  refine ⟨i.val,i.2,_,⟨univ.pi V,isOpen_set_pi finite_univ (fun j _ => ho j),rfl⟩,?_,?_,?_⟩
  · apply mem_univ_pi.mpr
    intro j
    change P i.val (t e j) ∈ V j
    rw [← data.projects i]
    exact mem j
  · intro ξ _ hit j
    apply sub j
    apply hv j
    change data.q i (P e (t ξ j)) ∈ V j
    rw [data.projects]
    exact hit j (mem_univ _)
  · intro ξ hξ g hg a b h
    exact fi g hg _ _ (short _ hξ _) (short _ hξ _) h


def CutFor (b : O → O) (e : O) := 0 < e ∧ e < ω₁ ∧
    (∀ a < e, ∃ i < e, a < i) ∧ ∀ ξ < e, b ξ < e

/-- The bound b may include any other countable request per row.
In particular we can include supports of its deciding antichain. -/
theorem at_cut (P : ∀ i, X → S i) (H : ∀ i, Set (S i ≃ S i))
    (lab : X → O → L) (o : L) (t : O → J → X) (b : O → O)
    (hb : ∀ ξ < ω₁, b ξ < ω₁)
    (short : ∀ ξ < ω₁, ∀ j, Supported lab o (b ξ) (t ξ j))
    (hs : ∀ i < ω₁, HS (J → S i))
    (disj : ∀ i < ω₁, ∀ k < ω₁, ∀ a d, t i a = t k d → i = k)
    (lim : ∀ e, CutFor b e → AtCut P lab o e (H e)) :
    ∃ e, CutFor b e ∧ Approx (H e) ((fun ξ => P e ∘ t ξ) '' Iio e)
      (P e ∘ t e) (part lab e (t e)) := by
  obtain ⟨f,hf,dense⟩ := uniform lab t P hs b hb
  obtain ⟨e,pos,low,inc,closed⟩ := cut (fun i hi j hj => (hf i hi j hj).1)
  have cutb : CutFor b e :=
    ⟨pos,low,inc,fun ξ hξ => (hf ξ (hξ.trans low) ξ (hξ.trans low)).2.trans_lt
      (closed ξ hξ ξ hξ)⟩
  have supp : ∀ ξ < e, ∀ j, Supported lab o e (t ξ j) :=
    fun ξ hξ j r hr => short ξ (hξ.trans low) j r ((cutb.2.2.2 ξ hξ).le.trans hr)
  have own := lim e cutb
  have separate : ∀ i < e, ∀ k < e, ∀ a d,
      P e (t i a) = P e (t k d) → i = k := fun i hi k hk a d eq =>
    disj i (hi.trans low) k (hk.trans low) a d (own.retains (supp i hi a) (supp k hk d) eq)
  exact ⟨e,cutb,approx_at_cut (d := fun ξ => P e ∘ t ξ) pos low closed separate
    (eligible _ _ _) (dense _) (factors pos own supp)⟩


variable [TopologicalSpace X]

omit [Finite J] in
theorem in_closure {H : Set (X ≃ X)} {D : Set (J → X)} {y : J → X} {c : Colors J}
    (ap : Approx H D y c) : y ∈ closure D := by
  apply mem_closure_iff_nhds.mpr
  intro U hu
  rw [nhds_pi, Filter.mem_pi] at hu
  obtain ⟨F,_,V,hv,sub⟩ := hu
  obtain ⟨d,hd,ok,_⟩ := ap V hv ∅ finite_empty ∅ finite_empty (empty_subset _)
  exact ⟨d,sub (fun j _ => (ok j).1),hd⟩

/-- Use the lifting property only for a set from an initial segment and
the partition defined by the suffix of the next row. -/
theorem accumulation (P : ∀ i, X → S i) (H : ∀ i, Set (S i ≃ S i))
    (H' : Set (X ≃ X)) (lab : X → O → L) (o : L) (t : O → J → X) (b : O → O)
    (hb : ∀ ξ < ω₁, b ξ < ω₁)
    (short : ∀ ξ < ω₁, ∀ j, Supported lab o (b ξ) (t ξ j))
    (hs : ∀ i < ω₁, HS (J → S i))
    (disj : ∀ i < ω₁, ∀ k < ω₁, ∀ a d, t i a = t k d → i = k)
    (lim : ∀ e, CutFor b e → AtCut P lab o e (H e))
    (lift : ∀ e, CutFor b e → ∀ c : Colors J,
       (∀ a d, c a = c d → ∀ r ≥ e, lab (t e a) r = lab (t e d) r) →
       Approx (H e) ((fun ξ => P e ∘ t ξ) '' Iio e) (P e ∘ t e) c →
       Approx H' (t '' Iio e) (t e) c) :
    ∃ e, CutFor b e ∧ t e ∈ closure (t '' Iio e) := by
  obtain ⟨e,ok,ap⟩ := at_cut P H lab o t b hb short hs disj lim
  exact ⟨e,ok,in_closure (lift e ok _ (fun _ _ => label_eq.mp) ap)⟩

end TorontoCut
