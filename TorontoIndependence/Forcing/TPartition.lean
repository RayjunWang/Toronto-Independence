import TorontoIndependence.Forcing.TRankLift

/-!
# Partitions for a matching

A block has a rank and an optional exterior label. A genuine block
can be approached only at strictly higher ranks. An exterior block
is required to be rich at its own rank as well.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT

abbrev Classes (I : Type 1) := Pt I → Q I → Block I
def Below {I : Type 1} (b : Block I) (k : Rk) : Prop :=
  b.1 ≤ k ∧ (b.2 = none → b.1 < k)

variable {I : Type 1} {S : Set I} {D : Set (Layer I)} {T : Scene I}
variable {Y : Subname I} {r : Level I} {c : Classes I}

def Candidates (S : Set I) (c : Classes I) (b : Block I) :=
  {x | On S x ∧ ∃ p, Holds p (c x) b}

def Rich (S : Set I) (T : Scene I) (c : Classes I) :=
  ∀ x, On S x → ∀ p, FixedAt p (c x) → ∀ b, Below b (c x p).1 →
    ∀ F ⊆ T.tests, F.Finite → ∀ L : Set (Pt I), L.Finite →
      ∃ y, On S y ∧ y ∉ L ∧ ∃ q ≥ p, Holds q (c y) b ∧ Above q (fun v => Cell F v y x)

def LocalBound (S : Set I) (T : Scene I) (c : Classes I) :=
  ∀ x, On S x → ∀ p, ∃ q ≥ p, FixedAt q (c x) ∧ ∃ F ⊆ T.tests, F.Finite ∧
    ∀ y, On S y → y ≠ x → ∀ u ≥ q, FixedAt u (c y) →
      Above u (fun v => Cell F v y x) → Below (c y u) (c x q).1

structure Partition (S : Set I) (D : Set (Layer I)) (T : Scene I)
    (Y : Subname I) (c : Classes I) : Prop where
  reads : ∀ x, Name D (c x)
  actual : ∀ x p, (c x p).2 = none ↔ x = root x.ord ∧ Y x.ord p = true
  small : ∀ b, (Candidates S c b).Countable
  many : ∀ b p, ∀ L : Set (Pt I), L.Finite → ∃ y, On S y ∧ y ∉ L ∧
    ∃ q ≥ p, Holds q (c y) b
  localBound : LocalBound S T c
  rich : Rich S T c

/-- The owner of an exterior point can be assigned separately for each rank. -/
abbrev Owner (I : Type 1) := Rk → Pt I → I

open Classical in
noncomputable def classify (Y : Subname I) (r : Level I) (f : Owner I) : Classes I :=
  fun x p => (r x p,if x = root x.ord ∧ Y x.ord p = true then none else some (f (r x p) x))

variable {f : Owner I}

theorem classify.actual (Y : Subname I) (r : Level I) (f : Owner I) (x : Pt I) (p : Q I) :
    (classify Y r f x p).2 = none ↔ x = root x.ord ∧ Y x.ord p = true := by
  classical
  simp [classify]

theorem classify.name (hr : Ranked S D T Y r) (hy : Large D Y) (f : Owner I) (x : Pt I) :
    Name D (classify Y r f x) := by
  classical
  let g := fun b : Rk × Bool => (b.1,if x = root x.ord ∧ b.2 = true then none else some (f b.1 x))
  exact ((hr.reads x).pair (hy.reads x.ord)).map g

theorem classify.real {p : Q I} {a b : Rk}
    (yes : Holds p (Y a) true) (eq : Holds p (r (root a)) b) :
    Holds p (classify Y r f (root a)) (b,none) := by
  intro q pq
  exact Prod.ext (eq _ pq) ((classify.actual _ _ _ _ _).mpr ⟨rfl,yes _ pq⟩)

theorem classify.outer {p : Q I} {x : Pt I} {b : Rk} {k : I}
    (off : x ≠ root x.ord) (eq : Holds p (r x) b) (tag : f b x = k) :
    Holds p (classify Y r f x) (b,some k) := by
  intro q pq
  classical
  simp [classify,off,eq q pq,tag]

theorem classify.to_rank {p : Q I} {x : Pt I}
    (fix : FixedAt p (classify Y r f x)) : FixedAt p (r x) :=
  fun q le => congrArg Prod.fst (fix q le)

theorem classify.small (h : Space S D T) (hr : Ranked S D T Y r)
    (ct : ∀ b k, {x | On S x ∧ f b x = k}.Countable) (b : Block I) :
    (Candidates S (classify Y r f) b).Countable := by
  rcases b with ⟨b,_|k⟩
  · apply ((hr.countable h b).image (root (I := I))).mono
    rintro x ⟨_,p,hp⟩
    have all : ∀ q ≥ p, x = root x.ord ∧ Y x.ord q = true := fun q e =>
      (classify.actual _ _ _ _ _).mp (congrArg Prod.snd (hp q e))
    refine ⟨x.ord,⟨p,fun q e => (all q e).2,?_⟩,(all p le_rfl).1.symm⟩
    intro q e
    rw [← (all p le_rfl).1]
    exact congrArg Prod.fst (hp q e)
  · apply (ct b k).mono
    rintro x ⟨hx,p,hp⟩
    have mem : r x p = b := congrArg Prod.fst hp.now
    have eq := congrArg Prod.snd hp.now
    classical
    simp [classify,mem] at eq
    exact ⟨hx,eq.2⟩

theorem classify.localBound (hr : Ranked S D T Y r) (hy : Large D Y) (f : Owner I) :
    LocalBound S T (classify Y r f) := by
  intro x hx p
  obtain ⟨q,pq,fx,F,inc,fin,up⟩ := hr.upper _ hx p
  obtain ⟨v,qv,fix⟩ := (classify.name hr hy f x).stable q
  refine ⟨v,pq.trans qv,fix,F,inc,fin,?_⟩
  intro y sy ne w vw fy hit
  change Below _ (r x v)
  rw [fx _ qv]
  refine ⟨hr.weak inc fin up sy (qv.trans vw) (to_rank fy) hit,?_⟩
  intro h
  have all : ∀ u ≥ w, y = root y.ord ∧ Y y.ord u = true := fun u wu =>
    (actual _ _ _ _ _).mp ((congrArg Prod.snd (fy u wu)).trans h)
  have real : y = root y.ord := (all w le_rfl).1
  have yes : Holds w (Y y.ord) true := fun u wu => (all u wu).2
  let a := y.ord
  have step : ∀ a, y = root a → Holds w (Y a) true → r y w < r x q := by
    rintro i rfl iy
    exact up i ne w (qv.trans vw) iy (to_rank fy) hit
  exact step a real yes

def Exterior (S : Set I) (T : Scene I) (r : Level I) (f : Owner I) :=
  ∀ x, On S x → ∀ p, FixedAt p (r x) → ∀ b ≤ r x p, ∀ k,
    ∀ F ⊆ T.tests, F.Finite → ∀ L : Set (Pt I), L.Finite →
      ∃ y, On S y ∧ y ≠ root y.ord ∧ y ∉ L ∧ f b y = k ∧
        ∃ q ≥ p, Holds q (r y) b ∧ Above q (fun v => Cell F v y x)

theorem classify.partition (h : Space S D T) (hr : Ranked S D T Y r) (hy : Large D Y)
    (ct : ∀ b k, {x | On S x ∧ f b x = k}.Countable)
    (ext : Exterior S T r f) : Partition S D T Y (classify Y r f) := by
  refine ⟨classify.name hr hy f,actual _ _ _,classify.small h hr ct,?_,localBound hr hy f,?_⟩
  · rintro ⟨b,_|k⟩ p L fl
    · obtain ⟨a,ha,q,pq,yes,rb⟩ := hr.many h hy p b fl
      exact ⟨_,on_root a _,ha,q,pq,real yes rb⟩
    · obtain ⟨a,_,q,pq,_,rb⟩ := hr.many h hy p b fl
      obtain ⟨x,hx,diff,free,tag,v,qv,fix,_⟩ := ext (root a) (on_root _ _) q rb.fixed
        b rb.now.ge k ∅ (empty_subset _) finite_empty L fl
      exact ⟨x,hx,free,v,pq.trans qv,outer diff fix tag⟩
  · rintro x hx p fx ⟨b,_|k⟩ below F inc fin L fl
    · obtain ⟨a,free,q,pq,yes,rb,hit⟩ := hr.lower x hx p (to_rank fx) b (below.2 rfl)
        F inc fin L fl
      exact ⟨_,on_root _ _,free,q,pq,real yes rb,hit⟩
    · obtain ⟨y,hy',off,free,tag,q,pq,rb,hit⟩ :=
        ext x hx p (to_rank fx) b below.1 k F inc fin L fl
      exact ⟨y,hy',free,q,pq,outer off rb tag,hit⟩

end TT
