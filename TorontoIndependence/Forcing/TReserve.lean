import TorontoIndependence.Forcing.TCopyLift
import TorontoIndependence.Forcing.TPartition

/-!
# Exterior blocks

Each block reserves countably many copies over every member of a
countable family of representatives of a fiber. The same disjoint
label sets can be used for all ranks. Each remaining point is assigned
using a fixed injection of the whole set of points into the index set.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT

structure Room (I : Type 1) where
  slot : I × ℕ ↪ I
  other : Pt I ↪ I

variable {I : Type 1} {S : Set I} {D : Set (Layer I)} {T : Scene I}
variable {i : I} {Y : Subname I} {r : Level I} {B : Rk → Set (Pt I)}

namespace Room
def reserve (m : Room I) (S : Set I) (i : I) (B : Rk → Set (Pt I)) (b : Rk) (k : I) :=
  {y | cut S y ∈ B b ∧ ∃ n, y.lab i = some (m.slot (k,n))}

open Classical in
noncomputable def tag (m : Room I) (S : Set I) (i : I) (B : Rk → Set (Pt I)) : Owner I :=
  fun b y => if h : ∃ k, y ∈ m.reserve S i B b k then Classical.choose h else m.other y

theorem same (m : Room I) {y : Pt I} {b : Rk} {k : I}
    (hy : y ∈ m.reserve S i B b k) : m.tag S i B b y = k := by
  have ex : ∃ a, y ∈ m.reserve S i B b a := ⟨k,hy⟩
  unfold tag
  rw [dif_pos ex]
  obtain ⟨n,eq⟩ := hy.2
  obtain ⟨l,e⟩ := (Classical.choose_spec ex).2
  exact (Prod.mk.inj (m.slot.injective (Option.some.inj (e.symm.trans eq)))).1

theorem many (m : Room I) (fresh : i ∉ S) {x : Pt I} {b : Rk} (hx : x ∈ B b)
    (sx : On S x) (k : I) {L : Set (Pt I)} (fl : L.Finite) :
    ∃ y, On (insert i S) y ∧ cut S y = x ∧ y ≠ root y.ord ∧
      y.lab i ∉ ((fun f => f i) '' (Pt.lab '' L)) ∧ m.tag S i B b y = k := by
  let f := fun n => some (m.slot (k,n))
  have inj : Injective f :=
    fun _ _ eq => (Prod.mk.inj (m.slot.injective (Option.some.inj eq))).2
  obtain ⟨_,⟨⟨n,rfl⟩,skip⟩⟩ :=
    (infinite_range_of_injective inj).exists_notMem_finite ((fl.image Pt.lab).image (fun g => g i))
  let y := put i x (f n)
  have e : cut S y = x := (cut_put fresh _ _).trans (cut_eq sx)
  have off : y ≠ root y.ord := by
    intro eq
    have neq : y.lab i = none := congrArg (fun a => a.lab i) eq
    rw [show y.lab i = f n from at_put _ _ _] at neq
    cases neq
  refine ⟨y,on_put sx _ _,e,off,?_,m.same ⟨e.symm ▸ hx,n,at_put _ _ _⟩⟩
  rwa [show y.lab i = f n from at_put _ _ _]

theorem small (m : Room I) (fresh : i ∉ S) (rep : Representatives S T r B)
    (b : Rk) (k : I) :
    {y | On (insert i S) y ∧ m.tag S i B b y = k}.Countable := by
  classical
  let make := fun a : Pt I × ℕ => put i a.1 (some (m.slot (k,a.2)))
  have ct : (make '' (B b ×ˢ univ)).Countable :=
    ((rep b).1.prod (countable_univ (α := ℕ))).image _
  apply (ct.union ((countable_singleton k).preimage m.other.injective)).mono
  rintro y ⟨sy,tag⟩
  by_cases ex : ∃ a, y ∈ m.reserve S i B b a
  · obtain ⟨a,ha⟩ := ex
    have eq : a = k := (m.same ha).symm.trans tag
    subst a
    obtain ⟨n,hn⟩ := ha.2
    left
    refine ⟨(cut S y,n),⟨ha.1,mem_univ _⟩,?_⟩
    apply from_insert (on_put (on_cut S y) i _) sy
    · rw [cut_put fresh,cut_cut Subset.rfl]
    · rw [at_put,hn]
  · right
    change m.other y = k
    simpa only [Room.tag,dif_neg ex] using tag

end Room

namespace Paint
theorem exterior (m : Room I) (h : Space S D T) (fresh : i ∉ S) (off : dye i ∉ D)
    (rep : Representatives S T r B) (hr : Ranked S D T Y r) :
    Exterior (insert i S) (copy S i T) (fun x => r (cut S x)) (m.tag S i B) := by
  intro x hx p fx b le k F inc fin L fl
  obtain ⟨A,ia,fa,K,ik,fk,N,fn,splitF⟩ := split inc fin
  let z : Tuple I Unit := fun _ => x
  obtain ⟨v,pv,ready⟩ := prepare h i ik fk fn z p
  obtain ⟨w,vw,U,iu,fu,shr⟩ := shrink h ik fk z v
  have pw := pv.trans vw
  obtain ⟨a,ha,u,wu,ra,near⟩ := (rep b).2.2 (cut S x) (on_cut _ _) w (fx.mono pw)
    (le.trans_eq (fx w pw).symm) _ (union_subset ia iu) (fa.union fu)
  obtain ⟨y,hy,cy,away,skip,tag⟩ := m.many fresh ha ((rep b).2.1 _ ha) k
    (fl.union ((good i v).fin.image Prod.fst))
  have cell : ∀ s ≥ u, Cell (A ∪ U) s y x := by
    intro s us t ht
    have c := h.cl (union_subset ia iu ht)
    rw [← c.crop s y,cy,← c.crop s x]
    exact near _ us _ ht
  have vu := vw.trans wu
  let d : Tuple I Unit := fun _ => y
  have pat : Above u (Pattern K N (colors i v) d z) := by
    intro s us
    refine ⟨?_,ready _ (vu.trans us),?_⟩
    · intro j l g hg t ht e
      have a1 := (h.act (ik hg)).acts s
      have a2 := (h.act (ik ht)).acts s
      apply from_insert ((a1.mono (subset_insert _ _)).preserves hx)
        ((a2.mono (subset_insert _ _)).preserves hx) (S := S)
      · exact shr s (wu.trans us) d (fun _ => (cell s us).sub subset_union_right)
          j l g hg t ht (congrArg (cut S) e)
      · rw [a1.tail _ _ fresh,a2.tail _ _ fresh]
    · intro j g hg n _ w used
      exfalso
      apply skip
      refine ⟨_,mem_image_of_mem Pt.lab (Or.inr ⟨(g s y,n,w),used,rfl⟩),?_⟩
      exact ((h.act (ik hg)).acts s).tail y i fresh
  obtain ⟨q,uq,add,done⟩ := fill h off ik fk fn (good i v)
    (fun _ => hy) (fun _ => hx) pat
  have dur : res D u ≤ q := (res_subset (res_excl off) _).trans uq
  refine ⟨y,hy,away,fun mem => skip (mem_image_of_mem _ (mem_image_of_mem _ (Or.inl mem))),
    tag,q,pv.trans (Q.absorb vu uq add),?_,?_⟩
  · dsimp only
    rw [cy]
    exact ((hr.reads a).uses.restrict ra).mono dur
  · intro s qs t ht
    rcases splitF t ht with t'|⟨g,hg,n,hn,rfl⟩
    · exact (h.obs (union_subset ia iu) _ _).force cell _ (dur.trans qs) _ (Or.inl t')
    · exact done s qs () g hg n hn

theorem blocks (m : Room I) (h : Space S D T) (fresh : i ∉ S) (off : dye i ∉ D)
    (h' : Space (insert i S) (insert (dye i) D) (copy S i T)) (hy : Large D Y) :
    ∃ c, Partition (insert i S) (insert (dye i) D) (copy S i T) Y c := by
  have hr := rank.ranked h hy.reads
  obtain ⟨B,rep⟩ := hr.reps h
  have r' := hr.lift hy h' (subset_insert i _) (subset_insert _ _) h
    (old S i T).1 (transport h fresh off)
  have y' : Large (insert (dye i) D) Y :=
    ⟨fun a => (hy.reads a).mono (subset_insert _ _),hy.more⟩
  exact ⟨_,classify.partition h' r' y' (m.small fresh rep)
    (exterior m h fresh off rep hr)⟩

end Paint
end TT
