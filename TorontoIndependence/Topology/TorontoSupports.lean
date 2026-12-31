import TorontoIndependence.Topology.TorontoCut
import TorontoIndependence.Topology.TorontoNames
open Set Function Filter Topology Cardinal TorontoRanks TorontoThinning TorontoHS TorontoCut
open scoped Ordinal
universe u v w z

/-!
# Countable deciding families and the support cut

The countable coordinate alphabets of the fixed product are encoded by
natural numbers. Agreement on common coordinates implies compatibility.
In the forcing application the rows in this file come from antichains
deciding a name for a sequence. The entire system of decisions is in
the ground model. We prove the combinatorial countability, bounds and
evaluation facts for this representation.
-/
namespace TorontoSupports

variable {I : Type 1} {X : Type u} {J : Type v} {L : Type w}

abbrev Cond (I : Type 1) := Set (I × ℕ)

def Legal (p : Cond I) := p.Finite ∧ ∀ i j k, (i,j) ∈ p → (i,k) ∈ p → j = k

def Agree (p q : Cond I) := ∀ i j k, (i,j) ∈ p → (i,k) ∈ q → j = k

def Antichain (A : Set (Cond I)) :=
  (∀ p ∈ A, Legal p) ∧ ∀ p ∈ A, ∀ q ∈ A, Agree p q → p = q

theorem knaster (p : Rk → Cond I) (leg : ∀ a, Legal (p a)) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∀ a b, a < b → Agree (p (g a)) (p (g b)) :=
  TorontoThinning.product p (fun i => (leg i).1) (fun i => (leg i).2)

theorem ccc {A : Set (Cond I)} (ac : Antichain A) : A.Countable := by
  by_contra bad
  have le : #Rk ≤ #A := by
    rw [TorontoNames.card_index,aleph_one_le_iff,← not_le,mk_le_aleph0_iff]
    exact bad
  obtain ⟨f⟩ := (le_def _ _).mp le
  obtain ⟨g,mono,pair⟩ := knaster (fun a => (f a).val) (fun a => ac.1 _ (f a).2)
  let a : Rk := ⟨0,Ordinal.omega_pos _⟩
  obtain ⟨b,high⟩ := bound (countable_singleton a) id
  have ab : a < b := high _ rfl
  have eq : f (g a) = f (g b) :=
    Subtype.ext (ac.2 _ (f _).2 _ (f _).2 (pair _ _ ab))
  exact (mono ab).ne (f.injective eq)

/-- The contradiction in preservation of an old HS space by the tail.
If the later basic neighborhood contains the earlier point then the two
conditions deciding the rows can be used together. -/
theorem knaster_hs [TopologicalSpace X] (hs : HS X)
    (p : Rk → Cond I) (leg : ∀ a, Legal (p a)) (x : Rk → X)
    (U : Rk → Set X) (nb : ∀ a, U a ∈ 𝓝 (x a)) :
    ∃ a b, a < b ∧ Agree (p a) (p b) ∧ x a ∈ U b := by
  obtain ⟨g,hg,pair⟩ := knaster p leg
  by_contra missing
  apply hs.no_left (x ∘ g)
  intro b
  exact ⟨U (g b),nb _,fun a hab hit => missing ⟨_,_,hg hab,pair _ _ hab,hit⟩⟩

def low (stage : I → Rk) (e : O) (p : Cond I) :=
  ∀ a ∈ p, (stage a.1).val < e

variable {lab : X → O → L} {o : L}

def supp (lab : X → O → L) (o : L) (x : X) := {r | lab x r ≠ o}

theorem row_bound [Finite J] (stage : I → Rk) (lab : X → O → L) (o : L)
    (fin : ∀ x, (supp lab o x).Finite) (bd : ∀ x, ∀ r ∈ supp lab o x, r < ω₁)
    {A : Set (Cond I)} (ac : Antichain A) (row : Cond I → J → X) :
    ∃ b : O, b < ω₁ ∧ ∀ p ∈ A, low stage b p ∧
      ∀ j, Supported lab o b (row p j) := by
  have ct := ccc ac
  let C := ⋃ p ∈ A, (fun a : I × ℕ => (stage a.1).val) '' p
  let D := ⋃ p ∈ A, ⋃ j, supp lab o (row p j)
  have hc : C.Countable := ct.biUnion (fun p hp => ((ac.1 _ hp).1.image _).countable)
  have hd : D.Countable := ct.biUnion (fun p _ => countable_iUnion fun j => (fin _).countable)
  have low' : ∀ a ∈ C ∪ D, a < ω₁ := by
    rintro a (h|h)
    · obtain ⟨p,_,u,_,rfl⟩ := mem_iUnion₂.mp h
      exact (stage u.1).2
    · obtain ⟨p,_,h⟩ := mem_iUnion₂.mp h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact bd _ _ hj
  obtain ⟨b,hb,ok⟩ := bound_set (hc.union hd) low'
  refine ⟨b,hb,?_⟩
  intro p hp
  refine ⟨fun a ha => ok _ (Or.inl (mem_iUnion₂.mpr ⟨p,hp,a,ha,rfl⟩)),?_⟩
  intro j r hr
  by_contra bad
  exact hr.not_gt (ok _ (Or.inr (mem_iUnion₂.mpr ⟨p,hp,mem_iUnion.mpr ⟨j,bad⟩⟩)))


/-- Evaluation using only conditions supported below the cut. -/
def initial (A : O → Set (Cond I)) (row : O → Cond I → J → X)
    (G : Set (Cond I)) (e : O) : Set (J → X) :=
  {x | ∃ ξ < e, ∃ p ∈ A ξ, p ∈ G ∧ row ξ p = x}

def Reads (A : O → Set (Cond I)) (row : O → Cond I → J → X)
    (G : Set (Cond I)) (t : O → J → X) :=
  ∀ ξ < ω₁, (A ξ ∩ G).Nonempty ∧ ∀ p ∈ A ξ ∩ G, row ξ p = t ξ

/-- A single ground choice of bounds works for every filter
reading the decisions. The right side of the last equality uses
the initial segment of the decisions and the initial generic only. -/
theorem decisions [Finite J] (stage : I → Rk) (lab : X → O → L) (o : L)
    (fin : ∀ x, (supp lab o x).Finite) (bd : ∀ x, ∀ r ∈ supp lab o x, r < ω₁)
    (A : O → Set (Cond I)) (ac : ∀ ξ < ω₁, Antichain (A ξ))
    (row : O → Cond I → J → X) :
    ∃ b : O → O, (∀ ξ < ω₁, b ξ < ω₁) ∧
      (∀ ξ < ω₁, ∀ p ∈ A ξ, low stage (b ξ) p ∧ ∀ j, Supported lab o (b ξ) (row ξ p j)) ∧
      ∀ G t, Reads A row G t →
        (∀ ξ < ω₁, ∀ j, Supported lab o (b ξ) (t ξ j)) ∧
        ∀ e, CutFor b e → t '' Iio e = initial A row {p ∈ G | low stage e p} e := by
  have ex : ∀ ξ, ∃ a : O, ξ < ω₁ → a < ω₁ ∧ ∀ p ∈ A ξ, low stage a p ∧
      ∀ j, Supported lab o a (row ξ p j) := by
    intro ξ
    by_cases hi : ξ < ω₁
    · obtain ⟨a,ha,ok⟩ := row_bound stage lab o fin bd (ac _ hi) (row ξ)
      exact ⟨a,fun _ => ⟨ha,ok⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose b hb using ex
  refine ⟨b,fun ξ hi => (hb ξ hi).1,fun ξ hi => (hb ξ hi).2,?_⟩
  intro G t rd
  constructor
  · intro ξ hi
    obtain ⟨p,hp⟩ := (rd ξ hi).1
    rw [← (rd ξ hi).2 _ hp]
    exact ((hb ξ hi).2 p hp.1).2
  · intro e cut
    ext x
    constructor
    · rintro ⟨ξ,hξ,rfl⟩
      have hi := lt_trans hξ cut.2.1
      obtain ⟨p,hp⟩ := (rd ξ hi).1
      refine ⟨ξ,hξ,p,hp.1,⟨hp.2,?_⟩,(rd ξ hi).2 p hp⟩
      exact fun a ha => (((hb ξ hi).2 p hp.1).1 a ha).trans (cut.2.2.2 ξ hξ)
    · rintro ⟨ξ,hξ,p,hp,⟨inG,_⟩,rfl⟩
      exact ⟨ξ,hξ,((rd _ (hξ.trans cut.2.1)).2 _ ⟨hp,inG⟩).symm⟩

end TorontoSupports
