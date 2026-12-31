import TorontoIndependence.Forcing.TDecide

/-!
# Hereditary separability in terms of finite conditions

Tests are Boolean functions of the condition and a point. Comparison
requires all the tests of one row to agree with another row on a cone
compatible with both. This implies countable density for arbitrary sets
of labelled rows. A strong form supplies a row to use before the actual
finite requirements have been chosen.
-/
open Set Function TorontoRanks TorontoThinning TT.Q
namespace TT

abbrev Test (I : Type 1) := Q I → Pt I → Bool
abbrev Move (I : Type 1) := Q I → (Pt I ≃ Pt I)
abbrev Tuple (I : Type 1) (J : Type) := J → Pt I
abbrev Sample (I : Type 1) (J : Type) := Q I × Tuple I J

structure Scene (I : Type 1) where
  tests : Set (Test I)
  moves : Set (Move I)

variable {I : Type 1} {J : Type} {p q : Q I} {T : Scene I}
variable {x y z : Pt I} {F G : Set (Test I)} {a b : Tuple I J}

def Cell (F : Set (Test I)) (p : Q I) (x y : Pt I) :=
  ∀ t ∈ F, t p x = t p y

def Close (F : Set (Test I)) (p : Q I) (a b : Tuple I J) :=
  Above p fun q => ∀ j, Cell F q (a j) (b j)

theorem Cell.refl (F : Set (Test I)) (p : Q I) (x : Pt I) : Cell F p x x :=
  fun _ _ => rfl
theorem Cell.symm (h : Cell F p x y) : Cell F p y x := fun t ht => (h t ht).symm
theorem Cell.trans (h : Cell F p x y) (k : Cell F p y z) : Cell F p x z :=
  fun t ht => (h t ht).trans (k t ht)
theorem Cell.sub (h : Cell F p x y) (inc : G ⊆ F) : Cell G p x y :=
  fun t ht => h t (inc ht)

theorem Close.mono (h : Close F p a b) (e : p ≤ q) : Close F q a b :=
  fun r hr => h r (e.trans hr)
theorem Close.sub (h : Close F p a b) (inc : G ⊆ F) : Close G p a b :=
  fun r hr j => (h r hr j).sub inc

def FHS (T : Scene I) (J : Type) :=
  ∀ (p : Rk → Q I) (x : Rk → Tuple I J) (F : Rk → Set (Test I)),
    (∀ a, (F a).Finite) → (∀ a, F a ⊆ T.tests) →
      ∃ a b, a < b ∧ ∃ r, p a ≤ r ∧ p b ≤ r ∧ Close (F b) r (x a) (x b)

def Powers (T : Scene I) := ∀ J : Type, [Finite J] → FHS T J

theorem FHS.dense {A : Type 1} (hs : FHS T J) (p : A → Q I) (x : A → Tuple I J)
    (S : Set A) :
    ∃ D ⊆ S, D.Countable ∧ ∀ a ∈ S, ∀ q ≥ p a,
      ∀ F ⊆ T.tests, F.Finite → ∃ b ∈ D, ∃ r ≥ q, p b ≤ r ∧ Close F r (x b) (x a) := by
  classical
  by_contra miss
  let Row := A × Q I × Set (Test I)
  let before := fun (i : Rk) (f : ∀ j, j < i → Row) =>
    range (fun j : Iio i => (f j j.2).1) ∩ S
  let good := fun (i : Rk) (f : ∀ j, j < i → Row) (v : Row) =>
    v.1 ∈ S ∧ p v.1 ≤ v.2.1 ∧ v.2.2 ⊆ T.tests ∧ v.2.2.Finite ∧
      ∀ b ∈ before i f, ∀ r ≥ v.2.1, p b ≤ r → ¬ Close v.2.2 r (x b) (x v.1)
  have step : ∀ i f, ∃ v, good i f v := by
    intro i f
    have := TorontoHS.small i
    have ct : (before i f).Countable := (countable_range _).mono inter_subset_left
    by_contra! bad
    apply miss
    refine ⟨before i f,inter_subset_right,ct,?_⟩
    intro a ha q pq E inc fin
    by_contra! gap
    exact bad (a,q,E) ⟨ha,pq,inc,fin,gap⟩
  choose run hr using step
  let v := wellFounded_lt.fix (C := fun _ : Rk => Row) run
  have ok : ∀ i, good i (fun j _ => v j) (v i) := by
    intro i
    have e : v i = run i (fun j _ => v j) := wellFounded_lt.fix_eq _ _
    rw [e]
    exact hr _ _
  obtain ⟨i,k,ik,r,ir,kr,hit⟩ := hs (fun i => (v i).2.1) (fun i => x (v i).1)
    (fun i => (v i).2.2) (fun i => (ok i).2.2.2.1) (fun i => (ok i).2.2.1)
  exact (ok k).2.2.2.2 _ ⟨⟨⟨i,ik⟩,rfl⟩,(ok i).1⟩ r kr ((ok i).2.1.trans ir) hit

theorem FHS.earlier (hs : FHS T J) (p : Rk → Q I) (x : Rk → Tuple I J) :
    ∃ b, ∀ q ≥ p b, ∀ F ⊆ T.tests, F.Finite →
      {a | a < b ∧ ∃ r ≥ q, p a ≤ r ∧ Close F r (x a) (x b)}.Infinite := by
  classical
  have step : ∀ i : Rk, ∃ j, i < j ∧
      ∀ b > i, ∀ q ≥ p b, ∀ F ⊆ T.tests, F.Finite →
        ∃ a, i < a ∧ a < j ∧ ∃ r ≥ q, p a ≤ r ∧ Close F r (x a) (x b) := by
    intro i
    obtain ⟨D,sub,ct,h⟩ := hs.dense p x (Ioi i)
    obtain ⟨j,hj⟩ := bound (ct.insert i) id
    refine ⟨j,hj _ (Or.inl rfl),?_⟩
    intro b ib q qb F inc fin
    obtain ⟨a,ha,r,hq,hp,hit⟩ := h b ib q qb F inc fin
    exact ⟨a,sub ha,hj _ (Or.inr ha),r,hq,hp,hit⟩
  choose next high found using step
  let v : ℕ → Rk := Nat.rec zero (fun _ => next)
  have up : StrictMono v := strictMono_nat_of_lt_succ (fun n => high (v n))
  obtain ⟨b,hb⟩ := bound (countable_range v) id
  refine ⟨b,?_⟩
  intro q qb F inc fin
  have ex := fun n => found (v n) b (hb _ (mem_range_self _)) q qb F inc fin
  choose a lo hi ok using ex
  have mono : StrictMono a :=
    strictMono_nat_of_lt_succ fun n => (hi n).trans (lo (n+1))
  exact (infinite_range_of_injective mono.injective).mono (by
    rintro _ ⟨n,rfl⟩
    exact ⟨(hi n).trans (hb _ (mem_range_self (f := v) (n+1))),ok n⟩)

/-- When a sequence has a fixed coordinate, retaining this coordinate
has no effect on the comparison. -/
theorem moving (go : ∀ M : Set J, ∀ p : Rk → Q I, ∀ x : Rk → Tuple I M,
    (∀ a b, a < b → ∀ i j, x a i ≠ x b j) →
    ∀ F : Rk → Set (Test I), (∀ a, (F a).Finite) → (∀ a, F a ⊆ T.tests) →
      ∃ a b, a < b ∧ ∃ r, p a ≤ r ∧ p b ≤ r ∧ Close (F b) r (x a) (x b))
    [Finite J] : FHS T J := by
  intro p x F fin inc
  obtain ⟨g,up,R,rows⟩ := thin x (fun y => {y}) countable_singleton
  let y : Rk → Tuple I (↥(Rᶜ)) := fun a j => x (g a) j.val
  obtain ⟨a,b,ab,r,hr,hs,hit⟩ := go Rᶜ (p ∘ g) y
    (fun _ _ lt i _ eq => i.property (rows.collision lt eq).1) (F ∘ g) (fun _ => fin _) (fun _ => inc _)
  refine ⟨_,_,up ab,r,hr,hs,?_⟩
  intro q rq j
  by_cases hj : j ∈ R
  · rw [show x (g a) j = x (g b) j from rows.same j hj a b]
    exact .refl _ _ _
  · exact hit q rq ⟨j,hj⟩

end TT
