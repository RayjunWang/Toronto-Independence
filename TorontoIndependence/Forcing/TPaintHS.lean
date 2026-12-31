import TorontoIndependence.Forcing.TPaintRows
import TorontoIndependence.Forcing.TReserve

/-!
# The finite comparison property survives the copy step

The transformations and tests can be chosen separately in each row.
The later ones are fixed before the earlier row is selected.
-/

open Set Function TorontoRanks TT.Q TT.Pt
namespace TT.Paint

variable {I : Type 1} {J L : Type} {S : Set I} {D : Set (Layer I)} {T : Scene I}
variable {i : I} {K : Set (Move I)} {N : Set ℕ}

theorem compare_rows [Finite J] [Finite L] (h : Space S D T) (fresh : i ∉ S)
    (off : dye i ∉ D) {p : Rk → Q I} {y : Rk → Tuple I L} (pos : J → L)
    (ma : Marks (insert i S) i p y) :
    ∃ b, ∀ B ⊆ T.tests, B.Finite → ∀ K ⊆ T.moves, K.Finite →
      ∀ N : Set ℕ, N.Finite → Prepared i K N (y b ∘ pos) (p b) →
        ∃ a < b, ∃ q, p a ≤ q ∧ p b ≤ q ∧ Close B q (y a) (y b) ∧
          ∀ s ≥ q, ∀ j, ∀ m ∈ K, ∀ n ∈ N,
            color S i m n s (y a (pos j)) = color S i m n s (y b (pos j)) := by
  obtain ⟨b,near⟩ := (h.hs L).earlier p y
  refine ⟨b,?_⟩
  intro B ib fb K ik fk N fn ready
  let K' := insert (unitMove I) K
  have ik' : K' ⊆ T.moves := insert_subset h.group.one ik
  obtain ⟨v,bv,U,iu,fu,shr⟩ := shrink h ik' (fk.insert _) (y b) (p b)
  obtain ⟨w,vw,Z,fz,pre⟩ := preimages h ik fk ((good i (p b)).fin.image Prod.fst) v
  obtain ⟨R,fr,ok⟩ := skip ma b fz
  obtain ⟨a,⟨lt,u,wu,au,hit⟩,skipA⟩ :=
    (near w (bv.trans vw) _ (union_subset ib iu) (fb.union fu)).exists_notMem_finite fr
  have vu := vw.trans wu
  have bu := bv.trans vu
  let A := colors i (p b) ∪ colors i (p a)
  have pat : Above u (Pattern K N A (y a ∘ pos) (y b ∘ pos)) := by
    intro s us
    have bs := bu.trans us
    have keep : ∀ j k, ∀ m ∈ K', ∀ g ∈ K', m s (y a j) = g s (y a k) →
        m s (y b j) = g s (y b k) := by
      intro j k m hm g hg eq
      have oldm := (h.act (ik' hm)).acts s
      have oldg := (h.act (ik' hg)).acts s
      apply from_insert ((oldm.mono (subset_insert _ _)).preserves (ma.small b j))
        ((oldg.mono (subset_insert _ _)).preserves (ma.small b k)) (S := S)
      · exact shr s (vu.trans us) _ (fun j => (hit s us j).sub subset_union_right) j k
          m hm g hg (congrArg (cut S) eq)
      · have e := congrArg (fun x => x.lab i) eq
        rw [oldm.tail _ i fresh,oldg.tail _ i fresh] at e ⊢
        exact ma.labels a b j k e
    refine ⟨fun _ _ _ hm _ hg => keep _ _ _ (Or.inr hm) _ (Or.inr hg),?_,?_⟩
    · intro j m hm n hn
      obtain ⟨c,used⟩ := ready s bs j m hm n hn
      exact ⟨_,Or.inl used⟩
    · intro j m hm n _ c used
      change (m s (y a (pos j)),n,c) ∈ A at used
      change (m s (y b (pos j)),n,c) ∈ A
      rcases used with later|earlier
      · have eq := ok a skipA (pos j)
          (pre s (wu.trans us) _ hm _ ⟨(m s (y a (pos j)),n,c),later,rfl⟩)
        rw [← eq]
        exact Or.inl later
      · have sm := (((h.act (ik hm)).acts s).mono (subset_insert i S)).preserves
          (ma.small a (pos j))
        obtain ⟨l,eq,mark⟩ := ma.mark a b _ _ _ earlier sm
        have same : m s (y b (pos j)) = y b l :=
          keep (pos j) l m (Or.inr hm) (unitMove I) (Or.inl rfl) eq.symm
        rw [same]
        exact Or.inl mark
  obtain ⟨q,uq,sub,agree⟩ := fill h off ik fk fn (ma.compat _ _ lt)
    (fun j => ma.small _ (pos j)) (fun j => ma.small _ (pos j)) pat
  exact ⟨a,lt,q,Q.absorb au uq (subset_union_right.trans sub),
    Q.absorb bu uq (subset_union_left.trans sub),
    ((h.lower (union_subset ib iu) hit).sub subset_union_left).mono
      ((res_subset (res_excl off) _).trans uq),agree⟩

theorem powers (h : Space S D T) (fresh : i ∉ S) (off : dye i ∉ D) :
    Powers (copy S i T) := by
  intro J _ p x F fin inc
  choose B ib fb K ik fk N fn splitF using fun a => split (inc a) (fin a)
  let y : Rk → Tuple I J := fun a => cut (insert i S) ∘ x a
  choose q pq ready using fun a => prepare h i (ik a) (fk a) (fn a) (y a) (p a)
  obtain ⟨f,up,k,z,eq,ma⟩ := marked i q y (fun _ _ => on_cut _ _)
  obtain ⟨b,near⟩ := compare_rows h fresh off (Sum.inl (β := Fin k)) ma
  have en : z b ∘ Sum.inl = y (f b) := funext (eq b)
  obtain ⟨a,lt,r,ar,br,oldbits,bits⟩ := near _ (ib (f b)) (fb (f b)) _ (ik (f b)) (fk (f b))
    _ (fn (f b)) (en.symm ▸ ready (f b))
  refine ⟨_,_,up lt,r,(pq _).trans ar,(pq _).trans br,?_⟩
  intro s rs j t ht
  have test := cl h (inc (f b) ht)
  have e : t s (y (f a) j) = t s (y (f b) j) := by
    rw [← eq a,← eq b]
    rcases splitF (f b) t ht with hb|⟨m,hm,n,hn,rfl⟩
    · exact oldbits s rs (.inl j) _ hb
    · exact bits s rs j m hm n hn
  exact (test.crop _ _).symm.trans (e.trans (test.crop _ _))

theorem space (h : Space S D T) (fresh : i ∉ S) (off : dye i ∉ D) :
    Space (insert i S) (insert (dye i) D) (copy S i T) := by
  refine ⟨fun {_} => cl h,fun {_} hm =>
    (h.act hm).mono (subset_insert _ _) (subset_insert _ _),h.group,fun {_ _} => close_under h,
    sep S i h.group,?_,powers h fresh off⟩
  intro a
  obtain ⟨t,ht,ok⟩ := h.tri a
  exact ⟨t,Or.inl ht,ok⟩

end TT.Paint
