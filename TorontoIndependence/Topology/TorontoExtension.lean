import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# A finite simultaneous extension lemma for the Toronto construction

This file checks a deterministic part of the argument. A matching is a finite
partial bijection with allowed graph T. A reference matching p specifies
paths. There are finitely many old bijections K. The new letter can be
traversed in either direction. A group of starting points may be divided
into classes. We must trace all the reference paths simultaneously from
nearby points, with no identification of reached points between classes.

The final existence theorem is not formalized in this file. In particular,
the forcing theorem and the bookkeeping of the product are not hypotheses
disguised as a Lean proof of the Toronto problem.
-/

namespace TorontoExtension
open Set
universe u v

variable {X : Type u} {I : Type v}

abbrev Reln (X : Type u) := Set (X × X)

/-- With false we go forward, with true we traverse an edge backwards. -/
def pair (b : Bool) (x y : X) : X × X := if b then (y,x) else (x,y)

def Edge (p : Reln X) (b : Bool) (x y : X) : Prop := pair b x y ∈ p

theorem Edge.rev {p : Reln X} {b : Bool} {x y : X} (e : Edge p b x y) :
    Edge p (!b) y x := by cases b <;> exact e

theorem Edge.mono {p q : Reln X} {b : Bool} {x y : X} (e : Edge p b x y)
    (h : p ⊆ q) : Edge q b x y := h e

structure Valid (T p : Reln X) : Prop where
  fin : p.Finite
  legal : p ⊆ T
  uniq : ∀ {b x y z}, Edge p b x y → Edge p b x z → y = z

def ends (p : Reln X) : Set X := Prod.fst '' p ∪ Prod.snd '' p

theorem ends_fin {p : Reln X} (h : p.Finite) : (ends p).Finite :=
  (h.image _).union (h.image _)

theorem Edge.start {p : Reln X} {b : Bool} {x y : X} (e : Edge p b x y) :
    x ∈ ends p := by
  cases b
  · exact Or.inl ⟨(x,y),e,rfl⟩
  · exact Or.inr ⟨(y,x),e,rfl⟩

theorem edge_insert {p : Reln X} {b c : Bool} {x y z w : X}
    (e : Edge (insert (pair b x y) p) c z w) :
    Edge p c z w ∨ (c = b ∧ z = x ∧ w = y) ∨ (c = (!b) ∧ z = y ∧ w = x) := by
  rcases (show pair c z w = pair b x y ∨ pair c z w ∈ p from e) with h | h
  · cases b <;> cases c <;> simp [pair] at h ⊢ <;> grind
  · exact .inl h

theorem Valid.add {T p : Reln X} {b : Bool} {x y : X} (hp : Valid T p)
    (leg : Edge T b x y) (empty : ¬ ∃ z, Edge p b x z) (fresh : y ∉ ends p) :
    Valid T (insert (pair b x y) p) := by
  refine ⟨hp.fin.insert _,insert_subset leg hp.legal,?_⟩
  intro c a u v hu hv
  rcases edge_insert hu with h | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rcases edge_insert hv with h' | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact hp.uniq h h'
    · exact (empty ⟨_,h⟩).elim
    · exact (fresh h.start).elim
  · rcases edge_insert hv with h' | ⟨_,_,rfl⟩ | ⟨he,_,_⟩
    · exact (empty ⟨_,h'⟩).elim
    · rfl
    · simp at he
  · rcases edge_insert hv with h' | ⟨he,_,_⟩ | ⟨_,_,rfl⟩
    · exact (fresh h'.start).elim
    · simp at he
    · rfl

/-- The old bijections reachable in at most n old steps, including staying put. -/
def moves (K : Set (X ≃ X)) : ℕ → Set (X ≃ X)
  | 0 => {Equiv.refl X}
  | n+1 => moves K n ∪ ⋃ h ∈ K, (fun k => h.trans k) '' moves K n

theorem moves_fin {K : Set (X ≃ X)} (h : K.Finite) (n : ℕ) : (moves K n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih => exact ih.union (h.biUnion fun _ _ => ih.image _)

theorem moves_id (K : Set (X ≃ X)) (n : ℕ) : Equiv.refl X ∈ moves K n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact Or.inl ih

abbrev Region (I : Type v) (X : Type u) := Set (I × X)

def Safe (K : Set (X ≃ X)) (n : ℕ) (R : Region I X) (i : I) (x : X) :=
  ∀ h ∈ moves K n, (i,h x) ∈ R

variable {K : Set (X ≃ X)} {n : ℕ} {R S : Region I X} {i : I} {x : X}

theorem Safe.here (a : Safe K n R i x) : (i,x) ∈ R :=
  a (Equiv.refl _) (moves_id _ _)

theorem Safe.mono (a : Safe K n R i x) (rs : R ⊆ S) : Safe K n S i x :=
  fun h hh => rs (a h hh)

theorem Safe.weaken (a : Safe K (n+1) R i x) : Safe K n R i x :=
  fun h hh => a h (Or.inl hh)

theorem Safe.step (a : Safe K (n+1) R i x) {h : X ≃ X} (hh : h ∈ K) :
    Safe K n R i (h x) := by
  intro k hk
  exact a (h.trans k) (Or.inr (mem_iUnion₂.mpr ⟨h,hh,k,hk,rfl⟩))

/-- Marks for old paths do not overlap across classes. -/
def Apart (R : Region I X) := ∀ {i j x}, (i,x) ∈ R → (j,x) ∈ R → i = j

def Guard (K : Set (X ≃ X)) (n : ℕ) (R : Region I X) (q : Reln X) :=
  ∀ {i b x y}, (i,x) ∈ R → Edge q b x y → Safe K n R i y

/-- A new endpoint can be chosen with a disjoint old orbit up to any finite length. -/
theorem fresh {A F : Set X} (hk : K.Finite) (hA : A.Infinite) (hF : F.Finite)
    (n : ℕ) :
    ∃ y ∈ A, ∀ h ∈ moves K n, h y ∉ F := by
  have hb : (⋃ h ∈ moves K n, h ⁻¹' F).Finite :=
    (moves_fin hk n).biUnion fun h _ => hF.preimage h.injective.injOn
  obtain ⟨y,hy,h⟩ := hA.exists_notMem_finite hb
  exact ⟨y,hy,fun k hk hky => h (mem_iUnion₂.mpr ⟨k,hk,hky⟩)⟩


abbrev Tube (X : Type u) := ℕ → X → Set X

/-- V gives neighborhoods, decreasing in the remaining number of steps.
No topological axiom is needed by the combinatorial argument. -/
structure Rules (K : Set (X ≃ X)) (T p : Reln X) (V : Tube X) : Prop where
  fin : K.Finite
  ok : Valid T p
  narrow : ∀ {n a}, V (n+1) a ⊆ V n a
  sep : ∀ {n a a' u}, u ∈ V n a → u ∈ V n a' → a = a'
  old : ∀ {n a u} {h : X ≃ X}, h ∈ K → u ∈ V (n+1) a → h u ∈ V n (h a)
  plenty : ∀ {n b a a' u}, Edge p b a a' → u ∈ V (n+1) a → u ≠ a →
    {v | v ∈ V n a' ∧ Edge T b u v}.Infinite

/-- Every edge of q approximates some reference edge. -/
def Near (p q : Reln X) (V : Tube X) (n : ℕ) :=
  ∀ {b x y}, Edge q b x y → ∃ a a', Edge p b a a' ∧ x ∈ V n a ∧ y ∈ V n a'

structure State (K : Set (X ≃ X)) (T p : Reln X) (V : Tube X) (n : ℕ)
    (q : Reln X) (R : Region I X) : Prop where
  val : Valid T q
  sub : p ⊆ q
  near : Near p q V n
  fin : R.Finite
  apart : Apart R
  guard : Guard K n R q

variable {T p q : Reln X} {V : Tube X}

theorem State.weaken (a : State K T p V (n+1) q R) (r : Rules K T p V) :
    State K T p V n q R := by
  refine ⟨a.val,a.sub,?_,a.fin,a.apart,fun hr e => (a.guard hr e).weaken⟩
  intro b x y h
  obtain ⟨s,t,e,hs,ht⟩ := a.near h
  exact ⟨s,t,e,r.narrow hs,r.narrow ht⟩

/-- Single demand. If the directed value is already present, it can be reused.
Otherwise add a fresh edge and enlarge the marked region. -/
theorem one (rules : Rules K T p V) (s : State K T p V n q R)
    {a a' : X} {b : Bool} (ref : Edge p b a a')
    (close : x ∈ V (n+1) a) (sx : Safe K n R i x) :
    ∃ (q' : Reln X) (R' : Region I X), q ⊆ q' ∧ R ⊆ R' ∧ State K T p V n q' R' ∧
       ∃ y, Edge q' b x y := by
  classical
  by_cases had : ∃ y, Edge q b x y
  · exact ⟨q,R,Subset.rfl,Subset.rfl,s,had⟩
  have ne : x ≠ a := fun he => had ⟨a',he.symm ▸ ref.mono s.sub⟩
  obtain ⟨y,⟨hy,leg⟩,new⟩ := fresh rules.fin (rules.plenty ref close ne)
    ((ends_fin s.val.fin).union (s.fin.image Prod.snd)) n
  have ny : y ∉ ends q := fun h => new (Equiv.refl _) (moves_id _ _) (Or.inl h)
  let R' := R ∪ (fun h : X ≃ X => (i,h y)) '' moves K n
  have inc : R ⊆ R' := subset_union_left
  have sy : Safe K n R' i y := fun h hh => Or.inr ⟨h,hh,rfl⟩
  have freshR : ∀ {j : I} {z : X}, (j,z) ∈ R' →
      (j,z) ∈ R ∨ (j = i ∧ z ∉ ends q ∧ z ∉ Prod.snd '' R) := by
    rintro j z (h | ⟨k,hk,he⟩)
    · exact Or.inl h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact Or.inr ⟨rfl,fun e => new k hk (Or.inl e),fun e => new k hk (Or.inr e)⟩
  have ar : Apart R' := by
    intro j k z hj hk
    rcases freshR hj with hj | ⟨ej,_,nj⟩ <;> rcases freshR hk with hk | ⟨ek,_,nk⟩
    · exact s.apart hj hk
    · exact (nk ⟨_,hj,rfl⟩).elim
    · exact (nj ⟨_,hk,rfl⟩).elim
    · exact ej.trans ek.symm
  refine ⟨insert (pair b x y) q,R',subset_insert _ _,inc,?_,y,mem_insert _ _⟩
  refine ⟨s.val.add leg had ny,s.sub.trans (subset_insert _ _),?_,
          s.fin.union ((moves_fin rules.fin n).image _),ar,?_⟩
  · intro c u v e
    rcases edge_insert e with h | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact s.near h
    · exact ⟨a,a',ref,rules.narrow close,hy⟩
    · exact ⟨a',a,ref.rev,hy,rules.narrow close⟩
  · intro j c u v hj e
    rcases edge_insert e with h | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · have old : (j,u) ∈ R := (freshR hj).resolve_right (fun t => t.2.1 h.start)
      exact (s.guard old h).mono inc
    · have eq := ar hj (inc sx.here)
      exact eq.symm ▸ sy
    · have eq := ar hj sy.here
      exact eq.symm ▸ (sx.mono inc)


structure Seed (I : Type v) (X : Type u) where
  tag : I
  goal : X
  row : X

def Ready (K : Set (X ≃ X)) (V : Tube X) (n : ℕ) (R : Region I X)
    (D : Set (Seed I X)) :=
  ∀ d ∈ D, d.row ∈ V n d.goal ∧ Safe K n R d.tag d.row

def Filled (p q : Reln X) (D : Set (Seed I X)) :=
  ∀ d ∈ D, ∀ {b a'}, Edge p b d.goal a' → ∃ y, Edge q b d.row y

variable {D : Set (Seed I X)}

/-- Complete all currently needed edges. -/
theorem fill (rules : Rules K T p V) (s : State K T p V n q R)
    (ready : Ready K V (n+1) R D) (fd : D.Finite) :
    ∃ (q' : Reln X) (R' : Region I X), q ⊆ q' ∧ R ⊆ R' ∧ State K T p V n q' R' ∧
      Filled p q' D := by
  classical
  suffices ∀ L : Set (Seed I X × Bool), L.Finite → L ⊆ D ×ˢ univ →
      ∃ (q' : Reln X) (R' : Region I X), q ⊆ q' ∧ R ⊆ R' ∧ State K T p V n q' R' ∧
        ∀ d ∈ L, ∀ {a'}, Edge p d.2 d.1.goal a' → ∃ y, Edge q' d.2 d.1.row y by
    obtain ⟨q',R',e,f,s',full⟩ := this _ (fd.prod (finite_univ (α := Bool))) Subset.rfl
    exact ⟨q',R',e,f,s',fun d hd b _ h => full (d,b) ⟨hd,mem_univ _⟩ h⟩
  intro L fl
  induction L, fl using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨q,R,Subset.rfl,Subset.rfl,s,by simp⟩
  | @insert u L _ _ ih =>
    intro sub
    obtain ⟨q',R',e,f,s',prev⟩ := ih ((subset_insert _ _).trans sub)
    have hu := ready u.1 (sub (mem_insert _ _)).1
    by_cases has : ∃ a', Edge p u.2 u.1.goal a'
    · obtain ⟨a',ha⟩ := has
      obtain ⟨q'',R'',e',f',s'',ok⟩ := one rules s' ha hu.1 (hu.2.weaken.mono f)
      refine ⟨q'',R'',e.trans e',f.trans f',s'',?_⟩
      rintro d (rfl | hd) t he
      · exact ok
      · obtain ⟨y,hy⟩ := prev d hd he
        exact ⟨y,hy.mono e'⟩
    · refine ⟨q',R',e,f,s',?_⟩
      rintro d (rfl | hd) t he
      · exact (has ⟨_,he⟩).elim
      · exact prev d hd he

inductive Letter (X : Type u) where
  | old (h : X ≃ X)
  | jump (b : Bool)

def Step (K : Set (X ≃ X)) (p : Reln X) (x : X) : Letter X → X → Prop
  | .old h, y => h ∈ K ∧ h x = y
  | .jump b, y => Edge p b x y

inductive Run (K : Set (X ≃ X)) (p : Reln X) : X → List (Letter X) → X → Prop
  | nil (x : X) : Run K p x [] x
  | cons {x y z : X} {a : Letter X} {w : List (Letter X)} : Step K p x a y → Run K p y w z → Run K p x (a :: w) z

theorem Step.mono {q' : Reln X} {a : Letter X} {y : X}
    (h : Step K q x a y) (sub : q ⊆ q') : Step K q' x a y := by
  cases a with
  | old => exact h
  | jump => exact sub h

/-- The finite frontier after the current step. -/
def nextSeeds (K : Set (X ≃ X)) (p q : Reln X) (D : Set (Seed I X)) :=
  {e : Seed I X | ∃ d ∈ D, ∃ l, e.tag = d.tag ∧
     Step K p d.goal l e.goal ∧ Step K q d.row l e.row}

theorem finite_next (hk : K.Finite) (fp : p.Finite) (fq : q.Finite) (fd : D.Finite) :
    (nextSeeds K p q D).Finite := by
  let all (d : Seed I X) : Set (Seed I X) :=
    (fun h : X ≃ X => Seed.mk d.tag (h d.goal) (h d.row)) '' K ∪
      (fun a : X × X => Seed.mk d.tag a.1 a.2) '' (ends p ×ˢ ends q)
  have f : (⋃ d ∈ D, all d).Finite :=
    fd.biUnion fun _ _ => (hk.image _).union (((ends_fin fp).prod (ends_fin fq)).image _)
  apply f.subset
  rintro ⟨i,x,y⟩ ⟨d,hd,l,hi,e,e'⟩
  refine mem_iUnion₂.mpr ⟨d,hd,?_⟩
  change i = d.tag at hi
  subst i
  cases l with
  | old h =>
    obtain ⟨he,ex⟩ := (show h ∈ K ∧ h d.goal = x from e)
    obtain ⟨_,ey⟩ := (show h ∈ K ∧ h d.row = y from e')
    exact Or.inl ⟨h,he,by simp only [ex,ey]⟩
  | jump b =>
    have ex : Edge p b d.goal x := e
    have ey : Edge q b d.row y := e'
    exact Or.inr ⟨(x,y),⟨ex.rev.start,ey.rev.start⟩,rfl⟩

theorem ready_next (r : Rules K T p V) (s : State K T p V n q R)
    (ready : Ready K V (n+1) R D) : Ready K V n R (nextSeeds K p q D) := by
  rintro d' ⟨d,hd,l,hi,e,e'⟩
  obtain ⟨close,safe⟩ := ready d hd
  rw [hi]
  cases l with
  | old h =>
    obtain ⟨hh,ex⟩ := (show h ∈ K ∧ h d.goal = d'.goal from e)
    obtain ⟨_,ey⟩ := (show h ∈ K ∧ h d.row = d'.row from e')
    rw [← ex,← ey]
    exact ⟨r.old hh close,safe.step hh⟩
  | jump b =>
    have ref : Edge p b d.goal d'.goal := e
    have act : Edge q b d.row d'.row := e'
    obtain ⟨a,a',ha,hx,hy⟩ := s.near act
    obtain rfl := r.sep (r.narrow close) hx
    have eq := r.ok.uniq ref ha
    exact ⟨eq.symm ▸ hy,s.guard safe.here act⟩


/-- All words supported by p of length at most n are followed at once, in a
single finite extension. The resulting rows remain in their own regions. -/
theorem simulate (r : Rules K T p V) (s : State K T p V n q R)
    (fd : D.Finite) (ready : Ready K V n R D) :
    ∃ (q' : Reln X) (R' : Region I X), q ⊆ q' ∧ R ⊆ R' ∧ State K T p V 0 q' R' ∧
      ∀ d ∈ D, ∀ (w : List (Letter X)) (a : X),
        w.length ≤ n → Run K p d.goal w a →
        ∃ y, Run K q' d.row w y ∧ y ∈ V 0 a ∧ (d.tag,y) ∈ R' := by
  induction n generalizing q R D with
  | zero =>
    refine ⟨q,R,Subset.rfl,Subset.rfl,s,?_⟩
    intro d hd w a len path
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst w
    cases path
    exact ⟨_,.nil _,(ready d hd).1,(ready d hd).2.here⟩
  | succ n ih =>
    obtain ⟨q₁,R₁,qq,rr,s₁,full⟩ := fill r (s.weaken r) ready fd
    have rd₁ : Ready K V (n+1) R₁ D :=
      fun d hd => ⟨(ready d hd).1,(ready d hd).2.mono rr⟩
    obtain ⟨q₂,R₂,qs,rs,s₂,out⟩ :=
      ih s₁ (finite_next r.fin r.ok.fin s₁.val.fin fd) (ready_next r s₁ rd₁)
    refine ⟨q₂,R₂,qq.trans qs,rr.trans rs,s₂,?_⟩
    intro d hd w a len path
    cases path with
    | nil =>
      have narrow0 : ∀ t, V t d.goal ⊆ V 0 d.goal := by
        intro t
        induction t with
        | zero => exact Subset.rfl
        | succ _ hyp => exact r.narrow.trans hyp
      exact ⟨_,.nil _,narrow0 _ (rd₁ d hd).1,rs (rd₁ d hd).2.here⟩
    | @cons _ b a l w h path =>
      have get : ∃ y, Step K q₁ d.row l y := by
        cases l with
        | old k => exact ⟨k d.row,(show k ∈ K ∧ k d.row = k d.row from ⟨h.1,rfl⟩)⟩
        | jump _ => exact full d hd h
      obtain ⟨y,hy⟩ := get
      have mem : Seed.mk d.tag b y ∈ nextSeeds K p q₁ D :=
        ⟨d,hd,l,rfl,h,hy⟩
      obtain ⟨z,run,hit,inR⟩ := out _ mem w a (Nat.le_of_succ_le_succ len) path
      exact ⟨z,.cons (hy.mono qs) run,hit,inR⟩


/-! ## Obtaining the finite tubes from the topological matching condition -/
open Filter Topology

def reachable (K : Set (X ≃ X)) (L : Set X) : ℕ → Set X
  | 0 => L
  | n+1 => reachable K L n ∪ ⋃ h ∈ K, h '' reachable K L n

theorem reachable_fin {L : Set X} (hk : K.Finite) (hl : L.Finite) (n : ℕ) :
    (reachable K L n).Finite := by
  induction n with
  | zero => exact hl
  | succ _ ih => exact ih.union (hk.biUnion fun _ _ => ih.image _)

theorem reachable_base {L : Set X} (h : x ∈ L) (n : ℕ) :
    x ∈ reachable K L n := by
  induction n with
  | zero => exact h
  | succ _ ih => exact Or.inl ih

def viable (T p : Reln X) (U : X → Set X) (a : X) (b : Bool) :=
  {u | ∀ a', Edge p b a a' → u ≠ a → {v | v ∈ U a' ∧ Edge T b u v}.Infinite}

def tubes (K : Set (X ≃ X)) (T p : Reln X) (B : X → Set X) : Tube X
  | 0 => B
  | n+1 => fun a => tubes K T p B n a ∩
    (⋂ h ∈ K, h ⁻¹' tubes K T p B n (h a)) ∩
    (⋂ b : Bool, viable T p (tubes K T p B n) a b)

theorem tubes_sub (K : Set (X ≃ X)) (T p : Reln X) (B : X → Set X) (n : ℕ) (x : X) :
    tubes K T p B n x ⊆ B x := by
  induction n with
  | zero => exact Subset.rfl
  | succ _ ih => exact fun _ h => ih h.1.1

section Topological
variable [TopologicalSpace X]

def LocalSupply (T p : Reln X) :=
  ∀ {b a a'}, Edge p b a a' → ∀ W ∈ 𝓝 a',
    {u | u ≠ a → {v | v ∈ W ∧ Edge T b u v}.Infinite} ∈ 𝓝 a

theorem viable_nhds (good : LocalSupply T p) (hp : Valid T p)
    (U : X → Set X) (hu : ∀ x ∈ ends p, U x ∈ 𝓝 x) (a : X) (b : Bool) :
    viable T p U a b ∈ 𝓝 a := by
  by_cases e : ∃ a', Edge p b a a'
  · obtain ⟨a',edge⟩ := e
    apply mem_of_superset (good edge _ (hu _ edge.rev.start))
    intro u h v hv
    rw [hp.uniq hv edge]
    exact h
  · apply mem_of_superset (Filter.univ_mem (f := 𝓝 a))
    exact fun _ _ t edge => (e ⟨t,edge⟩).elim

theorem tubes_nhds (hk : K.Finite) (cont : ∀ h ∈ K, Continuous h) (hp : Valid T p)
    (good : LocalSupply T p) {B : X → Set X} {L : Set X} (incl : ends p ⊆ L)
    (i n : ℕ) (hb : ∀ a ∈ reachable K L (i+n), B a ∈ 𝓝 a) :
    ∀ a ∈ reachable K L i, tubes K T p B n a ∈ 𝓝 a := by
  induction n generalizing i with
  | zero => exact hb
  | succ n ih =>
    intro a ha
    have hprev := ih (i+1) (by rw [show i+1+n = i+n.succ by omega]; exact hb)
    refine inter_mem (inter_mem (hprev _ (Or.inl ha)) ?_) ?_
    · apply (biInter_mem hk).mpr
      intro h hh
      exact (cont h hh).continuousAt.preimage_mem_nhds
        (hprev (h a) (Or.inr (mem_biUnion hh (mem_image_of_mem h ha))))
    · apply iInter_mem.mpr
      exact fun b => viable_nhds good hp _ (fun _ e => hprev _ (reachable_base (incl e) _)) a b

/-- The required neighborhoods exist for any finite reference matching, finite
old alphabet and finite set of starts. -/
theorem prepare [T2Space X] (hk : K.Finite) (cont : ∀ h ∈ K, Continuous h)
    (hp : Valid T p) (good : LocalSupply T p) {L : Set X} (hl : L.Finite)
    (U : X → Set X) (hu : ∀ a, U a ∈ 𝓝 a) (n : ℕ) :
    ∃ V : Tube X, Rules K T p V ∧ (∀ a, V 0 a ⊆ U a) ∧
       (∀ a ∈ L ∪ ends p, V n a ∈ 𝓝 a) := by
  classical
  let A := reachable K (L ∪ ends p) n
  have fa : A.Finite := reachable_fin hk (hl.union (ends_fin hp.fin)) n
  obtain ⟨W,hw,sep⟩ := fa.t2_separation
  let B := fun a => if a ∈ A then U a ∩ W a else ∅
  have mem : ∀ {a y}, y ∈ B a → a ∈ A ∧ y ∈ U a ∧ y ∈ W a := by
    intro a y he
    by_cases had : a ∈ A
    · exact ⟨had,by simpa [B,had] using he⟩
    · simp [B,had] at he
  refine ⟨tubes K T p B,?_,fun a _ h => (mem (a := a) h).2.1,?_⟩
  · refine ⟨hk,hp,fun h => h.1.1,?_,?_,?_⟩
    · intro m a b y a₁ b₁
      obtain ⟨ha,_,ya⟩ := mem (tubes_sub _ _ _ _ _ _ a₁)
      obtain ⟨hb,_,yb⟩ := mem (tubes_sub _ _ _ _ _ _ b₁)
      by_contra ne
      exact disjoint_left.mp (sep ha hb ne) ya yb
    · intro m a u h hh hx
      exact mem_iInter₂.mp hx.1.2 h hh
    · intro m b a a' u e hv ne
      exact mem_iInter.mp hv.2 b a' e ne
  · apply tubes_nhds hk cont hp good (L := L ∪ ends p) subset_union_right 0 n
    rw [Nat.zero_add]
    intro a ha
    rw [show B a = U a ∩ W a from if_pos ha]
    exact inter_mem (hu a) ((hw a).2.mem_nhds (hw a).1)
end Topological


/-! ## The two versions used in the manuscript -/

/-- Close paths in a common extension, with preservation of all class inequalities. -/
def Tracks (K : Set (X ≃ X)) (p r : Reln X) (U : X → Set X) (n : ℕ)
    (D : Set (Seed I X)) :=
  ∃ R' : Region I X, Apart R' ∧
    ∀ d ∈ D, ∀ (w : List (Letter X)) (a : X), w.length ≤ n → Run K p d.goal w a →
      ∃ y, Run K r d.row w y ∧ y ∈ U a ∧ (d.tag,y) ∈ R'

theorem realize {U : X → Set X} (rules : Rules K T p V) (state : State K T p V n q R)
    (refineU : ∀ a, V 0 a ⊆ U a) (fd : D.Finite) (ready : Ready K V n R D) :
    ∃ r : Reln X, Valid T r ∧ q ⊆ r ∧ Tracks K p r U n D := by
  obtain ⟨q',R',inc,_,s,h⟩ := simulate rules state fd ready
  refine ⟨q',s.val,inc,R',s.apart,?_⟩
  intro d hd w a le hw
  obtain ⟨y,ty,hy,hy'⟩ := h d hd w a le hw
  exact ⟨y,ty,refineU a hy,hy'⟩

theorem Near.self {U : X → Set X} (ok : ∀ a ∈ ends p, a ∈ U a) :
    ∀ {b x y}, Edge p b x y → ∃ a a', Edge p b a a' ∧ x ∈ U a ∧ y ∈ U a' :=
  fun e => ⟨_,_,e,ok _ e.start,ok _ e.rev.start⟩

def initial (K : Set (X ≃ X)) (n : ℕ) (D : Set (Seed I X)) : Region I X :=
  ⋃ d ∈ D, (fun k : X ≃ X => (d.tag,k d.row)) '' moves K n

theorem initial_fin (hk : K.Finite) (n : ℕ) (hd : D.Finite) : (initial K n D).Finite :=
  hd.biUnion fun _ _ => (moves_fin hk n).image _

/-- The region criterion is a finite list of old equality tests and finite
exclusions. It suffices also when several reference rows coincide. -/
theorem away {U : X → Set X} (rules : Rules K T p V) (sub : ∀ a, V 0 a ⊆ U a)
    (ep : ∀ a ∈ ends p, a ∈ V n a)
    (fd : D.Finite) (cl : ∀ d ∈ D, d.row ∈ V n d.goal)
    (miss : ∀ d ∈ D, ∀ h ∈ moves K n, h d.row ∉ ends p)
    (diff : ∀ d ∈ D, ∀ e ∈ D, ∀ h ∈ moves K n, ∀ k ∈ moves K n,
       h d.row = k e.row → d.tag = e.tag) :
    ∃ r : Reln X, Valid T r ∧ p ⊆ r ∧ Tracks K p r U n D := by
  have dis : Apart (initial K n D) := by
    intro i j z hi hj
    obtain ⟨d,hd,h,hh,he⟩ := mem_iUnion₂.mp hi
    obtain ⟨e,he',k,hk,ke⟩ := mem_iUnion₂.mp hj
    simp only [Prod.mk.injEq] at he ke
    exact he.1.symm.trans ((diff _ hd _ he' _ hh _ hk (he.2.trans ke.2.symm)).trans ke.1)
  have guard : Guard K n (initial K n D) p := by
    intro i b x y hx edge
    obtain ⟨d,hd,h,hh,he⟩ := mem_iUnion₂.mp hx
    have eq : h d.row = x := congrArg Prod.snd he
    exact (miss _ hd _ hh (eq.symm ▸ edge.start)).elim
  apply realize rules (R := initial K n D) _ sub fd
  · intro d hd
    exact ⟨cl d hd,fun h hh => mem_iUnion₂.mpr ⟨d,hd,h,hh,rfl⟩⟩
  · exact ⟨rules.ok,Subset.rfl,Near.self ep,initial_fin rules.fin _ fd,dis,guard⟩

theorem marked {D : Set (Seed Unit X)} {U : X → Set X}
    (rules : Rules K T p V) (sub : ∀ a, V 0 a ⊆ U a)
    (ok : Valid T q) (pq : p ⊆ q) (near : Near p q V n)
    (fd : D.Finite) (cl : ∀ d ∈ D, d.row ∈ V n d.goal) :
    ∃ r : Reln X, Valid T r ∧ q ⊆ r ∧ Tracks K p r U n D := by
  let A := ends q ∪ Seed.row '' D
  let R := (fun x => ((),x)) '' (⋃ a ∈ A, (fun h : X ≃ X => h a) '' moves K n)
  have fin : R.Finite :=
    (((ends_fin ok.fin).union (fd.image _)).biUnion fun _ _ =>
      (moves_fin rules.fin n).image _).image _
  have safe : ∀ x ∈ A, Safe K n R () x := by
    intro a ha h hh
    exact ⟨h a,mem_iUnion₂.mpr ⟨a,ha,h,hh,rfl⟩,rfl⟩
  have guard : Guard K n R q :=
    fun _ edge => safe _ (Or.inl edge.rev.start)
  apply realize rules (R := R) _ sub fd
  · exact fun d hd => ⟨cl _ hd,safe _ (Or.inr (mem_image_of_mem _ hd))⟩
  · exact ⟨ok,pq,near,fin,fun _ _ => Subsingleton.elim _ _,guard⟩


section Applications
variable [TopologicalSpace X] [T2Space X]

/-- A neighborhood form suited to comparisons between two marked tuples.
q includes p and the compatible approximating pairs. -/
theorem marked_extension (hk : K.Finite) (cont : ∀ h ∈ K, Continuous h)
    (hp : Valid T p) (good : LocalSupply T p) {L : Set X} (hl : L.Finite)
    (U : X → Set X) (hu : ∀ a, U a ∈ 𝓝 a) (n : ℕ) :
    ∃ W : X → Set X, (∀ a ∈ L ∪ ends p, W a ∈ 𝓝 a) ∧
      ∀ q : Reln X, Valid T q → p ⊆ q →
      (∀ {b x y}, Edge q b x y → ∃ a a', Edge p b a a' ∧ x ∈ W a ∧ y ∈ W a') →
      ∀ D : Set (Seed Unit X), D.Finite → (∀ d ∈ D, d.row ∈ W d.goal) →
      ∃ r : Reln X, Valid T r ∧ q ⊆ r ∧ Tracks K p r U n D := by
  obtain ⟨V,rules,sub,ok⟩ := prepare hk cont hp good hl U hu n
  exact ⟨V n,ok,fun _ hq pq near _ fd cl => marked rules sub hq pq near fd cl⟩

/-- A set of old transformations containing the identity and closed under
composition and inversion. -/
structure OldGroup (H : Set (X ≃ X)) : Prop where
  id : Equiv.refl X ∈ H
  mul : ∀ {h k}, h ∈ H → k ∈ H → h.trans k ∈ H
  inv : ∀ {h}, h ∈ H → h.symm ∈ H

omit [TopologicalSpace X] [T2Space X] in
theorem OldGroup.moves_sub {H : Set (X ≃ X)} (group : OldGroup H) (inc : K ⊆ H)
    (n : ℕ) : moves K n ⊆ H := by
  induction n with
  | zero => exact singleton_subset_iff.mpr group.id
  | succ _ ih =>
    rintro h (old | comp)
    · exact ih old
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_iUnion₂.mp comp
      exact group.mul (inc ha) (ih hb)

variable {J : Type*}

/-- The old approximation test C, with classes given by the fibers of c. -/
def Approx (H : Set (X ≃ X)) (A : Set (J → X)) (z : J → X) (c : J → I) :=
  ∀ (W : J → Set X), (∀ j, W j ∈ 𝓝 (z j)) →
    ∀ F : Set X, F.Finite → ∀ G : Set (X ≃ X), G.Finite → G ⊆ H →
    ∃ d ∈ A, (∀ j, d j ∈ W j ∧ d j ∉ F) ∧
       ∀ j k, c j ≠ c k → ∀ h ∈ G, h (d j) ≠ d k

/-- For every finite alphabet and bound, a common extension and a single
approximating tuple witness all tests. Distinct tag classes cannot meet
at the end of any pair of these paths. -/
theorem avoidance_extension [Finite J] {H : Set (X ≃ X)} (group : OldGroup H)
    (inc : K ⊆ H) (hk : K.Finite) (cont : ∀ h ∈ K, Continuous h)
    (hp : Valid T p) (good : LocalSupply T p)
    {A : Set (J → X)} {z : J → X} {c : J → I} (ca : Approx H A z c)
    (U : X → Set X) (hu : ∀ a, U a ∈ 𝓝 a) {F : Set X} (hf : F.Finite) (n : ℕ) :
    ∃ (r : Reln X) (d : J → X) (B : Region I X),
      Valid T r ∧ p ⊆ r ∧ d ∈ A ∧ (∀ j, d j ∉ F) ∧ Apart B ∧
      ∀ j (w : List (Letter X)) (a : X), w.length ≤ n → Run K p (z j) w a →
        ∃ y, Run K r (d j) w y ∧ y ∈ U a ∧ (c j,y) ∈ B := by
  obtain ⟨V,rules,sub,ok⟩ := prepare hk cont hp good (finite_range z) U hu n
  let L := moves K n
  have fl : L.Finite := moves_fin hk _
  let bad := F ∪ ⋃ h ∈ L, h ⁻¹' ends p
  have fb : bad.Finite :=
    hf.union (fl.biUnion fun h _ => (ends_fin hp.fin).preimage h.injective.injOn)
  let G := (fun e : (X ≃ X) × (X ≃ X) => e.1.trans e.2.symm) '' (L ×ˢ L)
  have fg : G.Finite := (fl.prod fl).image _
  have gs : G ⊆ H := by
    rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact group.mul (group.moves_sub inc n ha) (group.inv (group.moves_sub inc n hb))
  obtain ⟨d,hd,hits,apart⟩ := ca (fun j => V n (z j))
    (fun j => ok _ (Or.inl (mem_range_self j))) bad fb G fg gs
  let start := fun j => Seed.mk (c j) (z j) (d j)
  have ep : ∀ a ∈ ends p, a ∈ V n a := fun a ha => mem_of_mem_nhds (ok a (Or.inr ha))
  have cl : ∀ s ∈ range start, s.row ∈ V n s.goal := by
    rintro _ ⟨j,rfl⟩
    exact (hits j).1
  have miss : ∀ s ∈ range start, ∀ h ∈ L, h s.row ∉ ends p := by
    rintro _ ⟨j,rfl⟩ h hh e
    exact (hits j).2 (Or.inr (mem_iUnion₂.mpr ⟨h,hh,e⟩))
  have diff : ∀ s ∈ range start, ∀ t ∈ range start, ∀ h ∈ L, ∀ k ∈ L,
      h s.row = k t.row → s.tag = t.tag := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h hh k hk' eq
    by_contra ne
    have mem : h.trans k.symm ∈ G := ⟨(h,k),⟨hh,hk'⟩,rfl⟩
    apply apart a b ne _ mem
    exact k.symm_apply_eq.mpr eq
  obtain ⟨r,goodr,pr,B,ab,path⟩ := away rules sub ep (finite_range start) cl miss diff
  exact ⟨r,d,B,goodr,pr,hd,fun j h => (hits j).2 (Or.inl h),ab,
    fun j => path (start j) (mem_range_self j)⟩
end Applications


/-! ## How the block ranks give the extension hypothesis

The value none marks membership in the distinguished subset. The value
some l marks the l-th exterior block at that rank. The source and target
partitions use the same indexing type for the matched blocks.
-/
section Blocks
variable {Γ Λ : Type*} [LinearOrder Γ] [TopologicalSpace X]

abbrev Code (Γ Λ : Type*) := Γ × Option Λ

def fits (c d : Code Γ Λ) : Prop :=
  if c.2 = none then c.1 < d.1 else c.1 ≤ d.1

structure Side (code : X → Code Γ Λ) : Prop where
  local_rank : ∀ a, {x | x ≠ a → fits (code x) (code a)} ∈ 𝓝 a
  rich : ∀ a c, fits c (code a) →
    ∀ U ∈ 𝓝 a, {y | y ∈ U ∧ code y = c}.Infinite

def matched (s t : X → Code Γ Λ) : Reln X :=
  {p | s p.1 = t p.2}

theorem transfer {s t : X → Code Γ Λ} (hs : Side s) (ht : Side t)
    {a b : X} (e : s a = t b) {W : Set X} (hw : W ∈ 𝓝 b) :
    {u | u ≠ a → {v | v ∈ W ∧ s u = t v}.Infinite} ∈ 𝓝 a := by
  apply mem_of_superset (hs.local_rank a)
  intro u hu ne
  have f : fits (s u) (t b) := e ▸ (show fits (s u) (s a) from hu ne)
  exact (ht.rich b (s u) f _ hw).mono (fun _ h => ⟨h.1,h.2.symm⟩)

theorem supply {s t : X → Code Γ Λ} (hs : Side s) (ht : Side t)
    (legal : p ⊆ matched s t) : LocalSupply (matched s t) p := by
  intro b a a' e W hw
  cases b
  · exact transfer hs ht (a := a) (b := a') (legal e) hw
  · have eq : s a' = t a := legal e
    apply mem_of_superset (transfer ht hs eq.symm hw)
    intro u hu ne
    exact (hu ne).mono (fun _ h => ⟨h.1,h.2.symm⟩)

end Blocks
end TorontoExtension
