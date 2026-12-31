import TorontoIndependence.Forcing.TMatchLift
import Mathlib.Data.Finite.Sum

/-!
# The matching step preserves comparison in every power

The two endpoints of each edge are extra coordinates. With the new
matching layer reduced to the union of the two marked matchings, they
supply all the initial edge comparisons for the path extension.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT.Pairing
variable {I : Type 1} {J L : Type} {M : Pairing I}
variable {K : Set (Move I)} {m : ℕ} {z : Tuple I J} {p q : Q I}

def Aligned (M : Pairing I) (p : Rk → Q I) (y : Rk → Tuple I L) :=
  ∀ a b, ∀ ⦃d x z⦄, Edge (M.graph (p a)) d x z →
    ∃ j k, y a j = x ∧ y a k = z ∧ Edge (M.graph (p b)) d (y b j) (y b k)

theorem mark (M : Pairing I) (p : Rk → Q I) (x : Rk → Tuple I J) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∃ n : ℕ,
      ∃ y : Rk → Tuple I (J ⊕ Bool × Fin n), (∀ a j, y a (.inl j) = x (g a) j) ∧
        M.Aligned (p ∘ g) y := by
  obtain ⟨g,up,n,a,en⟩ := TorontoThinning.enumerate (fun i => M.graph (p i)) (fun _ => M.graph_fin _)
  let y := fun i => Sum.elim (x (g i)) (fun j : Bool × Fin n =>
    if j.1 then (a i j.2).2 else (a i j.2).1)
  refine ⟨g,up,n,y,fun _ _ => rfl,?_⟩
  intro i k d u v e
  obtain ⟨j,eq⟩ := ((Set.range_eq_iff _ _).mp (en i)).2 _ e
  have ok : a k j ∈ M.graph (p (g k)) := ((Set.range_eq_iff _ _).mp (en k)).1 j
  cases d
  · exact ⟨.inr (false,j),.inr (true,j),congrArg Prod.fst eq,congrArg Prod.snd eq,ok⟩
  · exact ⟨.inr (true,j),.inr (false,j),congrArg Prod.snd eq,congrArg Prod.fst eq,ok⟩

theorem compare [Finite J] [Finite L] (pos : J → L)
    {p : Rk → Q I} {y : Rk → Tuple I L} (marks : M.Aligned p y)
    (ok : ∀ a, M.Resolved (p a))
    (small : ∀ a j, On M.S (y a (pos j))) :
    ∃ b, ∀ B ⊆ M.T.tests, B.Finite → ∀ K ⊆ M.T.moves, K.Finite →
      ∀ m, M.Prepared K m (y b ∘ pos) (p b) →
        ∃ a < b, ∃ v, p a ≤ v ∧ p b ≤ v ∧
          ∀ s ≥ v, ∀ j, ∀ w ∈ M.W K m, Cell B s (w s (y a (pos j))) (w s (y b (pos j))) := by
  obtain ⟨b,near⟩ := (M.old.hs L).earlier p y
  refine ⟨b,?_⟩
  intro B ib fb K ik fk m f
  obtain ⟨q,bq,F,g⟩ := guide f.ready ib fb
  have iw := watch_inc M.old ik g.inc m
  have fw := watch_fin fk g.fin m
  obtain ⟨a,ab,r,qr,ar,hit⟩ := (near q bq _ iw fw).nonempty
  obtain ⟨u,qu,au,ru,ready,gr⟩ := g.ok.trim (ok a) qr ar
  have old := (res_subset M.old_inc r).trans ru
  have close := (M.old.lower iw hit).mono old
  rw [g.same] at gr
  have st : M.Follows (p b) K F (y a ∘ pos) (fun _ _ => True) m m u := by
    refine ⟨bq.trans qu,ready,fun _ _ _ _ ne => (ne trivial).elim,?_⟩
    intro d x z e
    rw [gr] at e
    rcases e with eb|ea
    · exact ⟨x,z,eb,fun _ _ => Cell.refl _ _ _,fun _ _ => Cell.refl _ _ _⟩
    · obtain ⟨j,k,rfl,rfl,same⟩ := marks a b (d := d) (x := x) (z := z) ea
      exact ⟨_,_,same,fun s us => close s us j,fun s us => close s us k⟩
  obtain ⟨v,uv,all⟩ := simulate ik fk g f (small a) qu st
    (fun s us j => close s us (pos j))
  exact ⟨a,ab,v,au.trans uv,st.le.trans uv,fun s vs j w hw => (all s vs j w hw).1⟩

theorem powers (M : Pairing I) : Powers M.next := by
  classical
  intro J _ p x F fin inc
  let z := fun a => cut M.S ∘ x a
  have small : ∀ a j, On M.S (z a j) := fun _ _ => on_cut _ _
  choose B ib fb K ik fk m _ sub using fun a =>
    M.bounds (inc a) (fin a) (empty_subset _) finite_empty
  choose q pq f using fun a => prepare (ik a) (fk a) (m a) (small a) (p a)
  obtain ⟨g,up,n,y,e,marks⟩ := M.mark q z
  have sy : ∀ a j, On M.S (y a (.inl j)) := fun a j => (e a j).symm ▸ small _ _
  obtain ⟨b,near⟩ := compare (Sum.inl (β := Bool × Fin n)) marks (fun _ => (f _).ready) sy
  have eq : y b ∘ Sum.inl = z (g b) := funext (e b)
  obtain ⟨a,lt,v,av,bv,hit⟩ := near _ (ib (g b)) (fb (g b)) _ (ik (g b)) (fk (g b))
    (m (g b)) (eq.symm ▸ f (g b))
  refine ⟨_,_,up lt,v,(pq _).trans av,(pq _).trans bv,?_⟩
  intro s vs j t ht
  have c := M.cl (inc _ ht)
  have test : t s (z (g a) j) = t s (z (g b) j) := by
    rw [← e a,← e b]
    obtain ⟨w,hw,u,hu,rfl⟩ := sub _ t ht
    exact hit _ vs j _ hw _ hu
  exact (c.crop _ _).symm.trans (test.trans (c.crop _ _))

theorem space (M : Pairing I) : Space M.S M.dom M.next := by
  refine ⟨fun {_} => M.cl,fun {_} => M.legal,M.laws,fun {_ _} => M.closed,?_,?_,M.powers⟩
  · intro x y hx hy ne p
    obtain ⟨q,pq,t,ht,sep⟩ := M.old.sep x y hx hy ne p
    exact ⟨q,pq,t,M.previous.1 ht,sep⟩
  · intro a
    obtain ⟨t,ht,e⟩ := M.old.tri a
    exact ⟨t,M.previous.1 ht,e⟩

end TT.Pairing
