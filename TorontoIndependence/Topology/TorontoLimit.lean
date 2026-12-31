import TorontoIndependence.Topology.TorontoExtension
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Countable cuts and the lifting criterion for the limit argument

Pure ordinal and topological implications. The forcing facts that names have
countably many possible values and that old spaces stay hereditarily separable
under a Knaster tail are proved in the manuscript, not axiomatized here.
-/
namespace TorontoLimit
open Set Ordinal Cardinal TorontoExtension
open scoped Ordinal

abbrev O := Ordinal.{0}

lemma small {a : O} (h : a < ω₁) : Countable (Iio a) := by
  rw [← mk_le_aleph0_iff,Cardinal.mk_Iio_ordinal,lift_le_aleph0]
  exact lt_aleph_one_iff.mp (lt_omega_iff_card_lt.mp h)

/-- A bound for all requests with parameters below a fixed countable ordinal. -/
lemma step {f : O → O → O} (hf : ∀ i < ω₁, ∀ j < ω₁, f i j < ω₁)
    (a : O) (ha : a < ω₁) :
    ∃ b : O, a < b ∧ b < ω₁ ∧ ∀ i < a, ∀ j < a, f i j < b := by
  have := small ha
  let g := fun p : Iio a × Iio a => f p.1 p.2
  have hg : (⨆ p, g p) < ω₁ :=
    Ordinal.iSup_lt_omega_one fun p => hf _ (p.1.2.trans ha) _ (p.2.2.trans ha)
  refine ⟨Order.succ (max a (⨆ p, g p)), (le_max_left _ _).trans_lt (Order.lt_succ _),
    (isSuccLimit_omega _).succ_lt (max_lt ha hg),?_⟩
  intro i hi j hj
  exact ((Ordinal.le_iSup g (⟨i,hi⟩,⟨j,hj⟩)).trans (le_max_right _ _)).trans_lt
    (Order.lt_succ _)

/-- A positive countable limit closed under the simultaneous support bounds. -/
theorem cut {f : O → O → O} (hf : ∀ i < ω₁, ∀ j < ω₁, f i j < ω₁) :
    ∃ e : O, 0 < e ∧ e < ω₁ ∧ (∀ a < e, ∃ b < e, a < b) ∧
      ∀ i < e, ∀ j < e, f i j < e := by
  classical
  have ex : ∀ a : Iio (ω₁ : O), ∃ b : Iio (ω₁ : O), a < b ∧
      ∀ i < a.val, ∀ j < a.val, f i j < b.val := by
    intro a
    obtain ⟨b,hb,ho,hf'⟩ := step hf a a.2
    exact ⟨⟨b,ho⟩,hb,hf'⟩
  choose next hnext using ex
  let s := fun n : ℕ => next^[n] (⟨0,omega_pos _⟩ : Iio (ω₁ : O))
  let v := fun n => (s n).val
  have sn : ∀ n, s (n+1) = next (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have inc : ∀ n, v n < v (n+1) := by
    intro n
    change (s n).val < (s (n+1)).val
    rw [sn]
    exact (hnext _).1
  have ev : ∀ n, v n < ⨆ k, v k := fun n =>
    (inc n).trans_le (Ordinal.le_iSup v (n+1))
  refine ⟨⨆ n,v n, (show (0 : O) ≤ v 0 from le_rfl).trans_lt (ev 0),
    Ordinal.iSup_lt_omega_one (fun i => (s i).2),?_,?_⟩
  · intro a ha
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp ha
    exact ⟨v n,ev n,hn⟩
  · intro i hi j hj
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp (max_lt hi hj)
    have goal : f i j < v (n+1) := by
      change f i j < (s (n+1)).val
      rw [sn]
      exact (hnext (s n)).2 _ ((le_max_left _ _).trans_lt hn) _
        ((le_max_right _ _).trans_lt hn)
    exact goal.trans (ev _)


/-! ## A deterministic implication at a chosen cut

X is the ambient set at the limit, Y its earlier set at a cut e. For i<e the
family test i contains the preimages of basic product neighborhoods from
stage γᵢ. A label at i can encode the entire copy-label interval
[γᵢ,γᵢ₊₁). The relation E is equality of the final tuple's suffixes.
-/

open Filter Topology
universe u v w u' v'
variable {X : Type u} {Y : Type v} {J : Type w} {Λ : Type u'} {I : Type v'}
variable {e : O} {t : O → J → X} {lab : X → O → Λ} {c : J → I}

def Eligible (lab : X → O → Λ) (c : J → I) (i : O) (z : J → X) :=
  ∀ a b, c a ≠ c b → ∃ r, i ≤ r ∧ lab (z a) r ≠ lab (z b) r

/-- Uniform bounds for the indices of a dense projected subfamily. -/
def DenseBound (test : O → Set (Set (J → X))) (lab : X → O → Λ)
    (t : O → J → X) (c : J → I) (f : O → O → O) :=
  ∀ i < ω₁, ∀ η < ω₁, ∀ V ∈ test i, ∀ j < ω₁, η < j →
    Eligible lab c i (t j) → t j ∈ V →
    ∃ ξ, η < ξ ∧ ξ < f i η ∧ Eligible lab c i (t ξ) ∧ t ξ ∈ V

/-- A uniform upper bound can be used even though the actual countable
dense subfamily may depend on the generic filter. -/
theorem denseBound_of_sets {test : O → Set (Set (J → X))} {f : O → O → O}
    (chooseDense : ∀ i < ω₁, ∀ η < ω₁, ∃ B : Set O,
      (∀ ξ ∈ B, η < ξ ∧ ξ < f i η ∧ Eligible lab c i (t ξ)) ∧
      ∀ V ∈ test i, ∀ j < ω₁, η < j → Eligible lab c i (t j) → t j ∈ V →
        ∃ ξ ∈ B, t ξ ∈ V) :
    DenseBound test lab t c f := by
  intro i hi η hη V hV j hj hj' el hit
  obtain ⟨_,bd,dens⟩ := chooseDense i hi η hη
  obtain ⟨ξ,hξ,ok⟩ := dens V hV j hj hj' el hit
  exact ⟨ξ,(bd ξ hξ).1,(bd ξ hξ).2.1,(bd ξ hξ).2.2,ok⟩

/-- Repeated avoidance of a finite set costs only a bounded initial segment
when the tuple entries of different rows are disjoint. -/
theorem tail_avoid (epos : 0 < e) {d : O → J → Y}
    (disj : ∀ i < e, ∀ k < e, ∀ a b, d i a = d k b → i = k)
    {F : Set Y} (fin : F.Finite) :
    ∃ η < e, ∀ ξ < e, η < ξ → ∀ j, d ξ j ∉ F := by
  classical
  induction F,fin using Set.Finite.induction_on with
  | empty => exact ⟨0,epos,by simp⟩
  | @insert y F _ _ ih =>
    obtain ⟨η,hη,avoid⟩ := ih
    by_cases used : ∃ i < e, ∃ j, d i j = y
    · obtain ⟨i,hi,j,rfl⟩ := used
      refine ⟨max i η,max_lt hi hη,?_⟩
      intro ξ hξ hlt k bad
      rcases bad with eq | mem
      · exact ((le_max_left _ _).trans_lt hlt).ne (disj i hi ξ hξ j k eq.symm)
      · exact avoid ξ hξ ((le_max_right _ _).trans_lt hlt) k mem
    · refine ⟨η,hη,?_⟩
      intro ξ hξ hlt k bad
      rcases bad with eq | mem
      · exact used ⟨ξ,hξ,k,eq⟩
      · exact avoid ξ hξ hlt k mem

variable [TopologicalSpace Y]

/-- Every test around the projected tuple factors at some earlier stage,
which may also be chosen above all the named transformations. -/
def Factors (e : O) (test : O → Set (Set (J → X))) (lab : X → O → Λ)
    (t : O → J → X) (d : O → J → Y) (H : Set (Y ≃ Y)) :=
  ∀ W : J → Set Y, (∀ a, W a ∈ 𝓝 (d e a)) →
  ∀ G : Set (Y ≃ Y), G.Finite → G ⊆ H →
  ∃ i < e, ∃ V ∈ test i, t e ∈ V ∧
    (∀ ξ < e, t ξ ∈ V → ∀ a, d ξ a ∈ W a) ∧
    (∀ ξ < e, ∀ g ∈ G, ∀ a b, g (d ξ a) = d ξ b →
      ∀ r ≥ i, lab (t ξ a) r = lab (t ξ b) r)

/-- At the cut, the old tuple has property C for the full partition by
suffixes. This includes inequalities for transformations that need not be
parameters of the names for the dense subfamilies. -/
theorem approx_at_cut {f : O → O → O} {test : O → Set (Set (J → X))}
    {d : O → J → Y} {H : Set (Y ≃ Y)}
    (epos : 0 < e) (esmall : e < ω₁)
    (closed : ∀ i < e, ∀ η < e, f i η < e)
    (disj : ∀ i < e, ∀ k < e, ∀ a b, d i a = d k b → i = k)
    (suffix : Eligible lab c e (t e))
    (dense : DenseBound test lab t c f)
    (factors : Factors e test lab t d H) :
    Approx H (d '' Iio e) (d e) c := by
  intro W hw F fin G fg gh
  obtain ⟨i,hi,V,hV,hit,pullback,fixed⟩ := factors W hw G fg gh
  obtain ⟨η,hη,avoid⟩ := tail_avoid epos disj fin
  have eligible : Eligible lab c i (t e) := by
    intro a b ne
    obtain ⟨r,hr,diff⟩ := suffix a b ne
    exact ⟨r,hi.le.trans hr,diff⟩
  obtain ⟨ξ,hξ,bd,el,meet⟩ :=
    dense i (hi.trans esmall) η (hη.trans esmall) V hV e esmall hη eligible hit
  have low := bd.trans (closed i hi η hη)
  refine ⟨d ξ,⟨ξ,low,rfl⟩,fun j => ⟨pullback ξ low meet j,avoid ξ low hξ j⟩,?_⟩
  intro a b ne g hg eq
  obtain ⟨r,hr,diff⟩ := el a b ne
  exact diff (fixed ξ low g hg a b eq r hr)

end TorontoLimit
