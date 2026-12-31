import TorontoIndependence.Forcing.TRankDef

/-!
# Neighborhood characterizations of the ranks

The proofs use the choice of the least attainable bound. First get
nearby genuine points of at least a given rank, with a finite set
omitted. The minimum rank reachable under these restrictions is the
requested one.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT

variable {I : Type 1} {S : Set I} {D : Set (Layer I)} {T : Scene I}
variable {p q : Q I} {x : Pt I} {F : Set (Test I)}
variable {Y : Subname I} {r : Level I} {b : Rk}

def Upper (Y : Subname I) (r : Level I) (x : Pt I) (F : Set (Test I)) (p : Q I) :=
  ∀ a, root a ≠ x → ∀ q ≥ p, Holds q (Y a) true → FixedAt q (r (root a)) →
    Above q (fun v => Cell F v (root a) x) → r (root a) q < r x p

def UpperLaw (S : Set I) (T : Scene I) (Y : Subname I) (r : Level I) :=
  ∀ x, On S x → ∀ p, ∃ q ≥ p, FixedAt q (r x) ∧
    ∃ F ⊆ T.tests, F.Finite ∧ Upper Y r x F q

def LowerLaw (S : Set I) (T : Scene I) (Y : Subname I) (r : Level I) :=
  ∀ x, On S x → ∀ p, FixedAt p (r x) → ∀ b < r x p,
    ∀ F ⊆ T.tests, F.Finite → ∀ L : Set (Pt I), L.Finite →
      ∃ a, root a ∉ L ∧ ∃ q ≥ p, Holds q (Y a) true ∧ Holds q (r (root a)) b ∧
        Above q (fun v => Cell F v (root a) x)

structure Ranked (S : Set I) (D : Set (Layer I)) (T : Scene I)
    (Y : Subname I) (r : Level I) : Prop where
  reads : ∀ x, Name D (r x)
  upper : UpperLaw S T Y r
  lower : LowerLaw S T Y r

theorem rank.upper (h : Space S D T) (Y : Subname I) :
    UpperLaw S T Y (rank D T Y) := by
  intro x _ p
  obtain ⟨q,pq,hs,F,inc,fin,bound⟩ :=
    least.realize D T Y (fun a => rank D T Y (root a)) x p
  rw [← rank.eq] at hs bound
  obtain ⟨t,ht,tri⟩ := h.tri x.ord
  refine ⟨q,pq,hs,insert t F,insert_subset ht inc,fin.insert _,?_⟩
  intro a ne u qu yes fixed hit
  have e := hit u le_rfl _ (mem_insert t F)
  have le := (tri u (root a)).2 (e.trans ((tri u x).1 rfl))
  exact bound a le ne _ qu yes fixed (fun v m => (hit v m).sub (subset_insert _ _))

theorem rank.smaller (h : Space S D T) (read : ∀ a, Name D (Y a))
    (lt : b < rank D T Y x p) (inc : F ⊆ T.tests) (fin : F.Finite) :
    ∃ a, root a ≠ x ∧ ∃ q ≥ p, Holds q (Y a) true ∧ FixedAt q (rank D T Y (root a)) ∧
      b ≤ rank D T Y (root a) q ∧ Above q (fun v => Cell F v (root a) x) := by
  have fail : ¬ Bounds Y (fun a => rank D T Y (root a)) x b F (res D p) := by
    intro bd
    rw [rank.eq] at lt
    exact lt.not_ge (least.le ⟨_,le_rfl,res_over _ _,F,inc,fin,bd⟩)
  unfold Bounds at fail
  push Not at fail
  obtain ⟨a,_,ne,u,le,yes,fix,hit,ge⟩ := fail
  obtain ⟨q,pq,e,_⟩ := attach le
  have uq : res D u ≤ q := by rw [← e]; exact res_le _ _
  have rn := (rank.name D T Y (root a)).uses.restrict fix
  exact ⟨a,ne,q,pq,((read _).uses.restrict yes).mono uq,(rn.mono uq).fixed,
    ge.trans_eq (rn q uq).symm,((h.obs inc _ _).force hit).mono uq⟩

theorem rank.avoid (h : Space S D T) (read : ∀ a, Name D (Y a))
    (hx : On S x) (fx : FixedAt p (rank D T Y x))
    (lt : b < rank D T Y x p) (inc : F ⊆ T.tests) (fin : F.Finite)
    {L : Set (Pt I)} (fl : L.Finite) :
    ∃ a, root a ∉ L ∧ ∃ q ≥ p, Holds q (Y a) true ∧ FixedAt q (rank D T Y (root a)) ∧
      b ≤ rank D T Y (root a) q ∧ Above q (fun v => Cell F v (root a) x) := by
  let Z := insert x {z ∈ L | On S z}
  obtain ⟨u,pu,B,ib,fb,sep⟩ := h.distinguish (Z := Z) ((fl.sep _).insert x)
    (fun _ hz => by rcases hz with rfl|hz; exact hx; exact hz.2) p
  have lt' : b < rank D T Y x u := lt.trans_eq (fx u pu).symm
  obtain ⟨a,ne,q,uq,yes,f,ge,hit⟩ :=
    rank.smaller h read lt' (union_subset inc ib) (fin.union fb)
  refine ⟨a,?_,q,pu.trans uq,yes,f,ge,fun v l => (hit v l).sub subset_union_left⟩
  intro ha
  exact ne (sep q uq _ (Or.inr ⟨ha,on_root _ _⟩) _ (Or.inl rfl) ((hit _ le_rfl).sub subset_union_right))

theorem rank.lower (h : Space S D T) (read : ∀ a, Name D (Y a)) :
    LowerLaw S T Y (rank D T Y) := by
  classical
  intro x hx p fx b lt F inc fin L fl
  let U : Set Rk := {k | b ≤ k ∧ ∃ a, root a ∉ L ∧ ∃ q ≥ p,
    Holds q (Y a) true ∧ Holds q (rank D T Y (root a)) k ∧
      Above q (fun v => Cell F v (root a) x)}
  obtain ⟨a,ha,q,pq,yes,f,ge,hit⟩ := rank.avoid h read hx fx lt inc fin fl
  have ne : U.Nonempty := ⟨_,ge,a,ha,q,pq,yes,f,hit⟩
  let k := wellFounded_lt.min U ne
  obtain ⟨bk,y,hy,u,pu,yin,fy,matchx⟩ := (show k ∈ U from wellFounded_lt.min_mem _ _)
  suffices k = b by exact ⟨y,hy,u,pu,yin,this ▸ fy,matchx⟩
  by_contra neq
  obtain ⟨v,uv,fv,B,ib,fb,bd⟩ := rank.upper h Y (root y) (on_root _ _) u
  have by' := (lt_of_le_of_ne bk (Ne.symm neq)).trans_eq (fy v uv).symm
  obtain ⟨z,hz,w,vw,yz,fz,bz,matchy⟩ := rank.avoid h read (on_root y _) fv by'
    (union_subset inc ib) (fin.union fb) (fl.insert (root y))
  have inU : rank D T Y (root z) w ∈ U :=
    ⟨bz,z,fun hm => hz (Or.inr hm),w,pu.trans (uv.trans vw),yz,fz,fun t wt =>
      ((matchy t wt).sub subset_union_left).trans (matchx t (uv.trans (vw.trans wt)))⟩
  have small := bd z (fun e => hz (Or.inl e)) w vw yz fz
    (fun t wt => (matchy t wt).sub subset_union_right)
  exact wellFounded_lt.not_lt_min U inU (small.trans_eq (fy v uv))

theorem rank.ranked (h : Space S D T) (read : ∀ a, Name D (Y a)) :
    Ranked S D T Y (rank D T Y) :=
  ⟨rank.name _ _ _,rank.upper h Y,rank.lower h read⟩

end TT
