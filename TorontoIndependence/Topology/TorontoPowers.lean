import TorontoIndependence.Topology.TorontoSupports
open Set Function Topology Filter TorontoHS TorontoRanks TorontoCut TorontoSupports
open TorontoThinning TorontoExtension
open scoped Ordinal
universe u v w z

/-!
# Combining the tests at a limit of cofinality aleph-one

This file connects the counting, cut, approximation and thinning proofs.
Two hypotheses crossing models are kept explicit. For a final sequence
there are ground decision arrays. Their evaluations from a restricted
filter are available in the earlier model. For sets available at a cut,
the approximation property passes to the limit at the permitted lifts.
-/

namespace TorontoPowers
variable {X : Type u} [TopologicalSpace X] {J : Type v} [Finite J]
variable {S : O → Type w} [∀ i, TopologicalSpace (S i)]
variable {L : Type z} {I : Type 1}

def Separate {N : Type*} (t : O → N → X) :=
  ∀ i < ω₁, ∀ k < ω₁, ∀ a b, t i a = t k b → i = k

/-- Moving coordinates of a left-separated family still give a
left-separated family when the constant coordinates are removed. -/
theorem hs_of_moving
    (acc : ∀ M : Set J, ∀ t : O → M → X, Separate t →
      ∃ e, e < ω₁ ∧ t e ∈ closure (t '' Iio e)) : HS (J → X) := by
  classical
  apply of_no_left
  intro x sep
  obtain ⟨g,up,R,rows⟩ := thin x (fun y => {y}) countable_singleton
  let M := Rᶜ
  let z : Rk := ⟨0,Ordinal.omega_pos _⟩
  let clamp := fun a : O => if h : a < ω₁ then (⟨a,h⟩ : Rk) else z
  let t := fun (a : O) (j : M) => x (g (clamp a)) j
  have diff : Separate t := by
    intro a ha b hb i j he
    change x (g (clamp a)) i = x (g (clamp b)) j at he
    simp only [clamp,dif_pos ha,dif_pos hb] at he
    rcases lt_trichotomy a b with lt|lt|lt
    · exact (i.property (rows.collision (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) lt he).1).elim
    · exact lt
    · exact (j.property (rows.collision (a := ⟨b,hb⟩) (b := ⟨a,ha⟩) lt he.symm).1).elim
  obtain ⟨e,he,hit⟩ := acc M t diff
  let fill := fun (d : M → X) (j : J) =>
    if h : j ∈ M then d ⟨j,h⟩ else x (g z) j
  have cf : Continuous fill := by
    apply continuous_pi
    intro j
    by_cases hj : j ∈ M
    · simpa only [fill,dif_pos hj] using (continuous_apply (A := fun _ : M => X) ⟨j,hj⟩)
    · simp only [fill,dif_neg hj]
      exact continuous_const
  have eq : ∀ a, fill (t a) = x (g (clamp a)) := by
    intro a
    funext j
    by_cases hj : j ∈ M
    · simp [fill,hj,t]
    · simp only [fill,dif_neg hj]
      exact rows.same j (not_not.mp hj) _ _
  have before : ∀ a < e, g (clamp a) < g (clamp e) := by
    intro a ha
    apply up
    simp only [clamp,dif_pos he,dif_pos (ha.trans he)]
    exact ha
  obtain ⟨U,hu,ex⟩ := sep (g (clamp e))
  have nb : fill ⁻¹' U ∈ 𝓝 (t e) := cf.continuousAt.preimage_mem_nhds ((eq e).symm ▸ hu)
  obtain ⟨_,hit,a,ha,rfl⟩ := mem_closure_iff_nhds.mp hit _ nb
  exact ex _ (before a ha) ((eq a) ▸ (show fill (t a) ∈ U from hit))


def Captured (J : Type v) (X : Type u) (G : Set (Cond I)) (stage : I → Rk)
    (available : ∀ M : Set J, O → Set (Set (M → X))) :=
  ∀ M : Set J, ∀ t : O → M → X, Separate t →
    ∃ A row, (∀ ξ < ω₁, Antichain (A ξ)) ∧ Reads A row G t ∧
      ∀ e < ω₁, initial A row {p ∈ G | low stage e p} e ∈ available M e

def Lifts (P : ∀ i, X → S i) (H : ∀ i, Set (S i ≃ S i)) (H' : Set (X ≃ X))
    (lab : X → O → L) (o : L) (available : ∀ M : Set J, O → Set (Set (M → X))) :=
  ∀ M : Set J, ∀ e < ω₁, ∀ D ∈ available M e,
    (∀ x ∈ D, ∀ j, Supported lab o e (x j)) →
    ∀ y : M → X, ∀ c : Colors M,
    (∀ a d, c a = c d → ∀ r ≥ e, lab (y a) r = lab (y d) r) →
    Approx (H e) ((fun x => P e ∘ x) '' D) (P e ∘ y) c →
    Approx H' D y c

/-- The old-power, projection, support, and lift hypotheses imply that
the limit power is hereditarily separable. The chosen bound controls
both the entries and the antichains deciding them. -/
theorem limit_hs (P : ∀ i, X → S i) (H : ∀ i, Set (S i ≃ S i)) (H' : Set (X ≃ X))
    (lab : X → O → L) (o : L) (G : Set (Cond I)) (stage : I → Rk)
    (available : ∀ M : Set J, O → Set (Set (M → X)))
    (fin : ∀ x, (supp lab o x).Finite) (bd : ∀ x, ∀ r ∈ supp lab o x, r < ω₁)
    (hs : ∀ M : Set J, ∀ i < ω₁, HS (M → S i))
    (lim : ∀ e, 0 < e → e < ω₁ → (∀ a < e, ∃ i < e, a < i) → AtCut P lab o e (H e))
    (capture : Captured J X G stage available) (lift : Lifts P H H' lab o available) :
    HS (J → X) := by
  apply hs_of_moving
  intro M t disj
  obtain ⟨A,row,ac,rd,known⟩ := capture M t disj
  obtain ⟨b,hb,_,evaluate⟩ := decisions stage lab o fin bd A ac row
  obtain ⟨short,read⟩ := evaluate G t rd
  have cut : ∀ e, CutFor b e → AtCut P lab o e (H e) :=
    fun e ok => lim e ok.1 ok.2.1 ok.2.2.1
  have step : ∀ e, CutFor b e → ∀ c : Colors M,
       (∀ a d, c a = c d → ∀ r ≥ e, lab (t e a) r = lab (t e d) r) →
       Approx (H e) ((fun ξ => P e ∘ t ξ) '' Iio e) (P e ∘ t e) c →
       Approx H' (t '' Iio e) (t e) c := by
    intro e ok c eq ap
    have old : t '' Iio e ∈ available M e := (read e ok).symm ▸ known e ok.2.1
    have supp' : ∀ x ∈ t '' Iio e, ∀ j, Supported lab o e (x j) := by
      rintro _ ⟨ξ,hξ,rfl⟩ j r hr
      exact short ξ (lt_trans hξ ok.2.1) j r ((ok.2.2.2 ξ hξ).le.trans hr)
    apply lift M e ok.2.1 _ old supp' _ c eq
    rw [image_image]
    exact ap
  obtain ⟨e,good,hit⟩ := accumulation P H H' lab o t b hb short (hs M) disj cut step
  exact ⟨e,good.2.1,hit⟩

end TorontoPowers
