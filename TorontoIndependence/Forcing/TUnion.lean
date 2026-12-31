import TorontoIndependence.Forcing.TScene

/-!
# Unions of stages

A history records the initial space and the completed steps at indices
in an initial segment. A step extends the preceding union and transports
all the earlier approximation statements. We first prove the transport
law for every union, without assuming separability of the union.
-/

open Set Function TorontoRanks TT.Q TT.Pt
namespace TT

variable {I : Type 1} {J : Type} {S D : Set I}
variable {A B C : Scene I} {V : I → Scene I}

def Q.support (p : Q I) : Set I := {i | ∃ a ∈ p.facts, ∃ b, layer a = some (i,b)}

theorem Q.finite_support (p : Q I) : p.support.Finite := by
  let idx : Layer I → Set I := fun t => t.elim ∅ (fun x => {x.1})
  have f : (⋃ a ∈ p.facts, idx (layer a)).Finite :=
    p.fin.biUnion fun a _ => by cases layer a <;> simp [idx]
  apply f.subset
  rintro i ⟨a,ha,b,e⟩
  exact mem_iUnion₂.mpr ⟨a,ha,by simp [e,idx]⟩

theorem Q.over_iff {p : Q I} : Over (layers S) p ↔ p.support ⊆ S :=
  ⟨fun h _ ⟨_,ha,b,e⟩ => h _ ha _ b e,fun h a ha _ b e => h ⟨a,ha,b,e⟩⟩

def Ext (A B : Scene I) : Prop := A.tests ⊆ B.tests ∧ A.moves ⊆ B.moves

theorem Ext.trans (a : Ext A B) (b : Ext B C) : Ext A C :=
  ⟨a.1.trans b.1,a.2.trans b.2⟩

def joinStages (A : Scene I) (V : I → Scene I) (S : Set I) : Scene I :=
  ⟨{t | t ∈ A.tests ∨ ∃ i ∈ S, t ∈ (V i).tests},
   {h | h ∈ A.moves ∨ ∃ i ∈ S, h ∈ (V i).moves}⟩

theorem join_empty (A : Scene I) (V : I → Scene I) : joinStages A V ∅ = A := by
  simp [joinStages]

theorem join_ext (h : D ⊆ S) : Ext (joinStages A V D) (joinStages A V S) := by
  constructor <;> rintro u (e|⟨i,hi,incl⟩)
  · exact Or.inl e
  · exact Or.inr ⟨i,h hi,incl⟩
  · exact Or.inl e
  · exact Or.inr ⟨i,h hi,incl⟩

theorem step_ext {i : I} (h : i ∈ S) : Ext (V i) (joinStages A V S) :=
  ⟨fun _ ht => Or.inr ⟨_,h,ht⟩,fun _ hg => Or.inr ⟨_,h,hg⟩⟩

theorem join_congr {W : I → Scene I} (same : EqOn V W S) :
    joinStages A V S = joinStages A W S := by
  have eq : ∀ f : Scene I → Prop, (∃ i ∈ S, f (V i)) ↔ (∃ i ∈ S, f (W i)) := by
    intro f
    constructor <;> rintro ⟨i,hi,ok⟩ <;> exact ⟨i,hi,by simpa only [same hi] using ok⟩
  unfold joinStages
  congr 1
  · ext t
    exact or_congr Iff.rfl (eq (fun s => t ∈ s.tests))
  · ext u
    exact or_congr Iff.rfl (eq (fun s => u ∈ s.moves))

variable [LinearOrder I]

def Down (S : Set I) := ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ≤ i → j ∈ S

theorem Down.below {i : I} (d : Down S) (h : i ∉ S) : S ⊆ Iio i :=
  fun _ hj => lt_of_not_ge fun e => h (d hj e)
theorem Down.upto {i : I} (d : Down S) (h : i ∈ S) : Iic i ⊆ S :=
  fun _ hj => d h hj

theorem down_iio (i : I) : Down (Iio i) :=
  fun _ ha _ hb => lt_of_le_of_lt hb ha

structure History (A : Scene I) (V : I → Scene I) (S : Set I) : Prop where
  beginAt : Space ∅ (layers ∅) A
  init : Down S
  good : ∀ i ∈ S, Space (Iic i) (layers (Iic i)) (V i)
  grows : ∀ i ∈ S, Ext (joinStages A V (Iio i)) (V i)
  pass : ∀ i ∈ S, ∀ D, Down D → D ⊆ Iio i →
    Transports D (layers D) (joinStages A V D) (Iic i) (V i)

/-- Simultaneous bounds for a finite set of increasing requirements. -/
theorem bindFinite {X : Type*} {F : Set X} (fin : F.Finite) {P : I → X → Prop}
    (step : ∀ x ∈ F, ∃ i ∈ S, P i x) (up : ∀ i j, i ≤ j → j ∈ S → ∀ x, P i x → P j x)
    {k : I} (hk : k ∈ S) : ∃ i ∈ S, k ≤ i ∧ ∀ x ∈ F, P i x := by
  classical
  induction F,fin using Set.Finite.induction_on with
  | empty => exact ⟨k,hk,le_rfl,by simp⟩
  | @insert x F _ _ ih =>
    obtain ⟨i,hi,ki,s⟩ := ih (fun a h => step a (Or.inr h))
    obtain ⟨j,hj,t⟩ := step x (mem_insert _ _)
    rcases le_total i j with ij|ji
    · refine ⟨j,hj,ki.trans ij,?_⟩
      rintro y (rfl|hy)
      · exact t
      · exact up _ _ ij hj y (s _ hy)
    · refine ⟨i,hi,ki,?_⟩
      rintro y (rfl|hy)
      · exact up _ _ ji hi _ t
      · exact s _ hy

namespace History
variable {i k : I}

theorem grow (h : History A V S) (le : k ≤ i) (hi : i ∈ S) :
    Ext (V k) (V i) := by
  rcases le.eq_or_lt with e|lt
  · subst k; exact ⟨Subset.rfl,Subset.rfl⟩
  · exact (step_ext (A := A) (V := V) (S := Iio i) lt).trans (h.grows i hi)

theorem prior (h : History A V S) (d : Down D) (sub : D ⊆ S) : History A V D :=
  ⟨h.beginAt,d,fun _ m => h.good _ (sub m),fun _ m => h.grows _ (sub m),
   fun _ m => h.pass _ (sub m)⟩

theorem finite (h : History A V S) (hk : k ∈ S)
    {F : Set (Test I)} (ff : F.Finite) (inc : F ⊆ (joinStages A V S).tests)
    {K : Set (Move I)} (fk : K.Finite) (ik : K ⊆ (joinStages A V S).moves)
    {P : Set I} (fp : P.Finite) (ip : P ⊆ S) :
    ∃ i ∈ S, k ≤ i ∧ F ⊆ (V i).tests ∧ K ⊆ (V i).moves ∧ P ⊆ Iic i := by
  have ex : ∀ t ∈ F, ∃ j ∈ S, t ∈ (V j).tests := by
    intro t ht
    rcases inc ht with a|b
    · exact ⟨k,hk,(h.grows _ hk).1 (Or.inl a)⟩
    · exact b
  have ey : ∀ u ∈ K, ∃ j ∈ S, u ∈ (V j).moves := by
    intro u hu
    rcases ik hu with a|b
    · exact ⟨k,hk,(h.grows _ hk).2 (Or.inl a)⟩
    · exact b
  obtain ⟨l,hl,kl,tests⟩ := bindFinite ff (P := fun i t => t ∈ (V i).tests)
    ex (fun _ _ le hj _ ht => (h.grow le hj).1 ht) hk
  obtain ⟨m,hm,lm,moves⟩ := bindFinite fk (P := fun i u => u ∈ (V i).moves)
    ey (fun _ _ le hj _ hu => (h.grow le hj).2 hu) hl
  obtain ⟨i,hi,mi,p⟩ := bindFinite fp (P := fun i j => j ≤ i)
    (fun a ha => ⟨a,ip ha,le_rfl⟩) (fun _ _ le _ _ ha => ha.trans le) hm
  exact ⟨i,hi,kl.trans (lm.trans mi),fun t ht => (h.grow (lm.trans mi) hi).1 (tests t ht),
    fun u hu => (h.grow mi hi).2 (moves u hu),fun j hj => p j hj⟩

theorem transport (h : History A V S) (d : Down D) (sub : D ⊆ S) :
    Transports D (layers D) (joinStages A V D) S (joinStages A V S) := by
  by_cases eq : S ⊆ D
  · rw [Subset.antisymm sub eq]
    exact Transports.id _ _ _
  obtain ⟨k,hk,out⟩ := not_subset.mp eq
  intro J _ R av z hz c lift p ap q pq F inc ff K ik fk L fl
  let P := ⋃ j, {i | (z j).lab i ≠ none}
  have fp : P.Finite := finite_iUnion fun j => (z j).fin
  have ip : P ⊆ S := by
    intro i hi
    obtain ⟨j,ne⟩ := mem_iUnion.mp hi
    exact by_contra fun bad => ne (hz j i bad)
  obtain ⟨i,hi,ki,f,k',m⟩ := h.finite hk ff inc fk ik fp ip
  have zsmall : ∀ j, On (Iic i) (z j) :=
    fun j l hl => by_contra fun ne => hl (m (mem_iUnion.mpr ⟨j,ne⟩))
  have di : D ⊆ Iio i := fun a ha => (d.below out ha).trans_le ki
  exact h.pass _ hi D d di J R av z zsmall c
    (fun a b e l hl => lift a b e l (h.init hi hl)) p ap q pq F f ff K k' fk L fl

end History
end TT
