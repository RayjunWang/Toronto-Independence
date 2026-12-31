import TorontoIndependence.Forcing.TStep

/-!
# Names for subsets of the countable ordinals

A row lists a countable set of positive conditions. There is no
requirement of incompatibility. At a scheduled stage use only conditions
in the earlier layers. Whenever the possible positive ordinals become
bounded, include every ordinal. This normalization has no effect on any
cone where the named set is forced to be unbounded.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoNames
namespace TT

abbrev Listing (I : Type 1) := Rows (Q I)
variable {I : Type 1} {D : Set (Layer I)} {A : Listing I} {p q : Q I} {a : Rk}

def Yes (A : Listing I) (a : Rk) (p : Q I) := ∃ u ≤ p, Occurs A a u

def UnboundedAt (A : Listing I) (p : Q I) :=
  ∀ q ≥ p, ∀ b, ∃ a > b, ∃ r ≥ q, Yes A a r

def Blocked (A : Listing I) (p : Q I) :=
  ∃ b, ∀ a > b, ∀ r ≥ p, ¬ Yes A a r

theorem Yes.mono (y : Yes A a p) (pq : p ≤ q) : Yes A a q := by
  obtain ⟨u,up,h⟩ := y
  exact ⟨u,up.trans pq,h⟩

theorem Blocked.mono (h : Blocked A p) (pq : p ≤ q) : Blocked A q := by
  obtain ⟨b,k⟩ := h
  exact ⟨b,fun _ e _ l => k _ e _ (pq.trans l)⟩

theorem not_blocked (h : UnboundedAt A p) (pq : p ≤ q) : ¬ Blocked A q := by
  rintro ⟨b,hb⟩
  obtain ⟨a,ba,r,qr,ok⟩ := h q pq b
  exact hb a ba r qr ok

open Classical in
noncomputable def normalized (D : Set (Layer I)) (A : Listing I) : Subname I :=
  fun a p => decide (Yes A a (res D p) ∨ Blocked A (res D p))

theorem norm_iff : normalized D A a p = true ↔ Yes A a (res D p) ∨ Blocked A (res D p) :=
  by classical exact decide_eq_true_iff

theorem norm_mono (h : normalized D A a p = true) (pq : p ≤ q) :
    normalized D A a q = true :=
  norm_iff.mpr ((norm_iff.mp h).imp (fun y => y.mono (res_mono _ pq))
    (fun b => b.mono (res_mono _ pq)))

theorem norm_name (D : Set (Layer I)) (A : Listing I) (a : Rk) :
    Name D (normalized D A a) := by
  classical
  constructor
  · intro p
    simp only [normalized,res_res Subset.rfl]
  · intro p
    by_cases ex : ∃ q ≥ p, normalized D A a q = true
    · obtain ⟨q,pq,yes⟩ := ex
      exact ⟨q,pq,fun _ e => (norm_mono yes e).trans yes.symm⟩
    push Not at ex
    have no : ∀ q ≥ p, normalized D A a q = false := fun q m => by
      cases e : normalized D A a q
      · rfl
      · exact (ex q m e).elim
    exact ⟨p,le_rfl,fun _ m => (no _ m).trans (no _ le_rfl).symm⟩

def Old (D : Set (Layer I)) (A : Listing I) :=
  ∀ a p, Occurs A a p → Over D p

theorem Old.yes (h : Old D A) (yes : Yes A a p) : Yes A a (res D p) := by
  obtain ⟨u,up,e⟩ := yes
  exact ⟨u,fun _ m => ⟨up m,h _ _ e _ m⟩,e⟩

theorem Old.keep (h : Old D A) (yes : Yes A a p) :
    Holds p (normalized D A a) true := by
  obtain ⟨u,up,e⟩ := yes
  have le : u ≤ res D p := by simpa only [(h _ _ e).eq] using res_mono D up
  exact fun _ pq => norm_mono (norm_iff.mpr (Or.inl ⟨_,le,e⟩)) pq

theorem Old.large (h : Old D A) : Large D (normalized D A) := by
  refine ⟨norm_name _ _,?_⟩
  intro p b
  by_cases ex : ∃ a > b, ∃ q ≥ p, Yes A a q
  · obtain ⟨a,ba,q,pq,e⟩ := ex
    exact ⟨q,pq,a,ba,h.keep e⟩
  push Not at ex
  have blocked : Blocked A (res D p) := by
    refine ⟨b,?_⟩
    intro a ba q le y
    obtain ⟨r,pr,eq,_⟩ := attach le
    have yes : Yes A a (res D q) := h.yes y
    exact ex a ba r pr (yes.mono (by rw [← eq]; exact res_le _ _))
  obtain ⟨a,ba⟩ := larger b
  exact ⟨p,le_rfl,a,ba,fun _ e => norm_mono (norm_iff.mpr (Or.inr blocked)) e⟩

theorem norm_exact (h : UnboundedAt A p) (pq : p ≤ q)
    (yes : normalized D A a q = true) : Yes A a q :=
  ((norm_iff.mp yes).resolve_right
    (fun b => not_blocked h pq (b.mono (res_le _ _)))).mono (res_le _ _)

variable [LinearOrder I] [Nonempty I]

theorem schedule (size : Size I (Q I)) :
    ∃ Y : I → Subname I, (∀ i, Large (layers (Iio i)) (Y i)) ∧
      ∀ A : Listing I, ∃ i, Old (layers (Iio i)) A ∧ Y i = normalized (layers (Iio i)) A := by
  classical
  obtain ⟨f,hf⟩ := size.allocate Q.finite_support
  let Y := fun i => if Old (layers (Iio i)) (f i) then normalized (layers (Iio i)) (f i)
    else fun _ _ => true
  refine ⟨Y,?_,?_⟩
  · intro i
    dsimp [Y]
    split
    · next e => exact e.large
    · exact Large.whole _
  · intro A
    obtain ⟨i,eq,ready,_⟩ := hf A
    have old : Old (layers (Iio i)) A :=
      fun a p occ => Q.over_iff.mpr (fun _ h => ready a p occ _ h)
    exact ⟨i,old,by simp [Y,eq,old]⟩

end TT
