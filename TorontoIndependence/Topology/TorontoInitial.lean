import Mathlib.Data.Finite.Sum
import TorontoIndependence.Topology.TorontoThinning
open Filter Set Topology TorontoExtension TorontoRanks TorontoCopy TorontoHS TorontoThinning
universe u v w r

/-!
# Two dense extension arguments for the initial space

One may enlarge a finite bit condition to decide a whole finite square,
including dummy entries on or below the diagonal. The topology uses only
the prescribed triangular part. In this file the resulting finite square
is specified by a finite set of labels and a total bit table, of which
only the restriction to that square matters.
-/
namespace TorontoInitial

abbrev Table := Rk → Rk → Bool

noncomputable def test (B : Table) (x y : Rk) : Bool := by
  classical
  exact if x < y then B x y else decide (x = y)

theorem below (B : Table) {x y : Rk} (h : x < y) : test B x y = B x y := by
  simp [test,h]

theorem above (B : Table) {x y : Rk} (h : y < x) : test B x y = false := by
  simp [test,h.not_gt,h.ne']

def Agrees (S : Set Rk) (B D : Table) := ∀ x ∈ S, ∀ y ∈ S, D x y = B x y

theorem Agrees.test_eq {S : Set Rk} {B D : Table} (ok : Agrees S B D)
    {x y} (hx : x ∈ S) (hy : y ∈ S) : test D x y = test B x y := by
  simp [test,ok x hx y hy]

variable {J : Type*}

/-- At the earlier tuple x, meet the tests imposed by the later tuple z.
R marks the copied root positions. Equality patterns permit repeated entries. -/
theorem amalgamate (x z : J → Rk) (R : Set J) (B C : Table)
    (fixed : ∀ j ∈ R, x j = z j)
    (high : ∀ i ∉ R, ∀ j ∈ R, z j < x i)
    (late : ∀ i ∉ R, ∀ j, x j < z i)
    (pattern : ∀ i j, x i = x j → z i = z j)
    (bits : ∀ i j, B (x i) (x j) = C (z i) (z j)) :
    ∃ D, Agrees (range x) B D ∧ Agrees (range z) C D ∧
      ∀ i j, test D (x i) (z j) = test C (z i) (z j) := by
  classical
  have shared : ∀ i, x i ∈ range z → x i = z i := by
    rintro i ⟨j,e⟩
    have hj : j ∈ R := by
      by_contra h
      exact (late j h i).ne e.symm
    by_cases hi : i ∈ R
    · exact fixed i hi
    · exact ((high i hi j hj).ne e).elim
  let ref := fun v => if h : v ∈ range x then z (Classical.choose h) else v
  have transfer : ∀ i, ref (x i) = z i := by
    intro i
    dsimp [ref]
    rw [dif_pos (mem_range_self i)]
    exact pattern _ _ (Classical.choose_spec (mem_range_self i))
  let D : Table := fun u v =>
    if u ∈ range z ∧ v ∈ range z then C u v
    else if v ∈ range x then B u v else test C (ref u) v
  have ab : Agrees (range x) B D := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    dsimp [D]
    rw [if_pos (mem_range_self j)]
    split
    · next h => rw [bits,← shared i h.1,← shared j h.2]
    · rfl
  have ac : Agrees (range z) C D :=
    fun u hu v hv => if_pos ⟨hu,hv⟩
  refine ⟨D,ab,ac,?_⟩
  intro i j
  by_cases hi : i ∈ R
  · rw [fixed i hi]
    exact ac.test_eq (mem_range_self i) (mem_range_self j)
  by_cases hj : j ∈ R
  · rw [above _ (high i hi j hj),above _ ((high i hi j hj).trans (late i hi i))]
  · have nx : x i ∉ range z := by
      intro e
      exact (late i hi i).ne (shared i e)
    have nz : z j ∉ range x := by
      rintro ⟨k,e⟩
      exact (late j hj k).ne e
    rw [below _ (late j hj i)]
    dsimp only [D]
    rw [if_neg (fun h => nx h.1),if_neg nz,transfer]


/-- Any sequence of conditions with finite supports including the tuple
and test columns admits a pair that violates left separation. -/
theorem comparison [Finite J] (x : Rk → J → Rk) (S : Rk → Set Rk)
    (fin : ∀ a, (S a).Finite) (inc : ∀ a, range (x a) ⊆ S a) (B : Rk → Table) :
    ∃ a b : Rk, a < b ∧ ∃ D, Agrees (S a) (B a) D ∧ Agrees (S b) (B b) D ∧
      ∀ i, ∀ y ∈ S b, test D (x a i) y = test (B b) (x b i) y := by
  classical
  obtain ⟨f,up,n,P,en⟩ := enumerate S fin
  let z := fun i => Sum.elim (x (f i)) (P i)
  have covers : ∀ i, range (z i) = S (f i) := by
    intro i
    apply (Set.range_eq_iff _ _).mpr
    constructor
    · rintro (j|k)
      · exact inc _ (mem_range_self j)
      · exact ((Set.range_eq_iff _ _).mp (en i)).1 _
    · intro y hy
      obtain ⟨k,hk⟩ := ((Set.range_eq_iff _ _).mp (en i)).2 y hy
      exact ⟨.inr k,hk⟩
  let color := fun a => (fun i j => z a i = z a j, fun i j => B (f a) (z a i) (z a j))
  obtain ⟨g,hg,eq⟩ := homogeneous color
  obtain ⟨h,hh,R,rows⟩ := ordered (fun a => z (g a))
  let e := g ∘ h
  let a : Rk := ⟨0,Ordinal.omega_pos _⟩
  obtain ⟨b,hb⟩ := bound (countable_singleton a) id
  have ab : a < b := hb _ rfl
  have co : color (e a) = color (e b) := eq _ _
  have pat : ∀ i j, z (e a) i = z (e a) j → z (e b) i = z (e b) j :=
    fun i j => Eq.mp (congrFun (congrFun (Prod.mk.inj co).1 i) j)
  have bits : ∀ i j, B (f (e a)) (z (e a) i) (z (e a) j) =
      B (f (e b)) (z (e b) i) (z (e b) j) :=
    fun i j => congrFun (congrFun (Prod.mk.inj co).2 i) j
  obtain ⟨D,hd1,hd2,hit⟩ := amalgamate _ _ R _ _
    (fun j hj => rows.same j hj a b)
    (fun i hi j hj => lt_of_not_ge (rows.off i hi a b j hj))
    (fun i hi j => lt_of_not_ge (rows.new i hi a b ab j)) pat bits
  rw [covers] at hd1 hd2
  refine ⟨_,_,up (hg (hh ab)),D,hd1,hd2,?_⟩
  intro i y hy
  obtain ⟨k,rfl⟩ := ((Set.range_eq_iff _ _).mp (en (e b))).2 y hy
  exact hit (.inl i) (.inr k)


open scoped Ordinal

noncomputable def firstLimit : Rk := ⟨ω,Ordinal.omega0_lt_omega_one⟩

theorem room {S : Set Rk} (fin : S.Finite) :
    ∃ x < firstLimit, ∀ y ∈ S, y < firstLimit → y < x := by
  classical
  induction S,fin using Set.Finite.induction_on with
  | empty => exact ⟨⟨0,Ordinal.omega_pos _⟩,Ordinal.omega0_pos,by simp⟩
  | @insert y S _ _ ih =>
    obtain ⟨x,lt,high⟩ := ih
    by_cases small : y < firstLimit
    · have p : Order.succ y.val < ω := Ordinal.isSuccLimit_omega0.succ_lt small
      let z : Rk := ⟨Order.succ y.val,p.trans Ordinal.omega0_lt_omega_one⟩
      have yz : y < z := Order.lt_succ y.val
      refine ⟨max x z,max_lt lt p,?_⟩
      rintro a (rfl|mem) ha
      · exact yz.trans_le (le_max_right _ _)
      · exact (high _ mem ha).trans_le (le_max_left _ _)
    · refine ⟨x,lt,?_⟩
      rintro a (rfl|mem) ha
      · exact (small ha).elim
      · exact high a mem ha

/-- The finite ordinals can match all subbasic conditions at omega, while
omitting any finite set and respecting the prescribed finite square. -/
theorem accumulation (B : Table) {S F : Set Rk} (fin : S.Finite) (ff : F.Finite) :
    ∃ x < firstLimit, x ∉ F ∧ ∃ D, Agrees S B D ∧
      ∀ y ∈ S, test D x y = test B firstLimit y := by
  classical
  obtain ⟨x,hx,high⟩ := room (fin.union ff)
  have miss : x ∉ S ∪ F := fun h => (lt_irrefl x) (high x h hx)
  let D : Table := fun a b => if a = x then test B firstLimit b else B a b
  refine ⟨x,hx,fun h => miss (Or.inr h),D,?_,?_⟩
  · intro a ha b _
    exact if_neg fun he : a = x => miss (Or.inl (he ▸ ha))
  · intro y hy
    rcases lt_or_ge y firstLimit with lt|ge
    · rw [above _ (high _ (Or.inl hy) lt),above _ lt]
    · rw [below _ (hx.trans_le ge)]
      exact if_pos rfl

end TorontoInitial
