import TorontoIndependence.Forcing.TCut

/-!
# The full comparison and structural properties at any union
-/

open Set Function TorontoRanks TT.Q TT.Pt
namespace TT.History

variable {I : Type 1} [LinearOrder I] {S : Set I}
variable {A : Scene I} {V : I → Scene I}

theorem compare (h : History A V S) (ex : S.Nonempty) (J : Type) [Finite J] :
    MovingRows S (joinStages A V S) J := by
  classical
  intro p x F over small disj fin inc
  obtain ⟨k,hk⟩ := ex
  have step : ∀ a, ∃ i ∈ S, Over (layers (Iic i)) (p a) ∧ ∀ j, On (Iic i) (x a j) := by
    intro a
    let U := ⋃ j, {i | (x a j).lab i ≠ none}
    have fu : U.Finite := finite_iUnion fun j => (x a j).fin
    have iu : U ⊆ S := by
      intro i hi
      obtain ⟨j,ne⟩ := mem_iUnion.mp hi
      exact by_contra fun bad => ne (small a j i bad)
    obtain ⟨i,hi,_,_,_,sub⟩ := h.finite hk finite_empty (empty_subset _)
      finite_empty (empty_subset _) ((p a).finite_support.union fu)
      (union_subset (over_iff.mp (over a)) iu)
    refine ⟨i,hi,over_iff.mpr (fun _ e => sub (Or.inl e)),?_⟩
    intro j l hl
    exact by_contra fun ne => hl (sub (Or.inr (mem_iUnion.mpr ⟨j,ne⟩)))
  choose stage mem ph xh using step
  obtain ⟨f,hf⟩ := dense_rows h stage mem p x
  obtain ⟨e,pos,_,closed⟩ := closed_index f
  let N := segment stage e
  have sub : N ⊆ S := segment_sub h.init mem e
  have av : Available N (layers N) (past p x e) := by
    rintro _ ⟨a,ha,rfl⟩
    have m : Iic (stage a) ⊆ N := segment_upto ha
    exact ⟨(ph a).mono (layers_mono m),fun j => (xh a j).mono m⟩
  have ap := compare_cut h mem hf disj ph pos closed
  have lift := h.transport (down_segment stage e) sub J _ av (x e) (small e)
    (tailEq N (x e)) (fun i j eq k _ => eq k) _ ap
  obtain ⟨_,⟨a,ha,rfl⟩,r,re,ra,hit,_⟩ :=
    lift _ le_rfl _ (inc e) (fin e) _ (empty_subset _) finite_empty _ finite_empty
  exact ⟨a,e,ha,r,ra,re,hit⟩

theorem joined (h : History A V S) : Space S (layers S) (joinStages A V S) := by
  classical
  by_cases empty : S = ∅
  · rw [empty,join_empty]
    exact h.beginAt
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr empty
  have cl : ∀ t ∈ (joinStages A V S).tests, Clopen S (layers S) t := by
    rintro t (ht|⟨i,hi,ht⟩)
    · exact (h.beginAt.cl ht).mono (empty_subset _) (layers_mono (empty_subset _))
    · exact ((h.good _ hi).cl ht).mono (h.init.upto hi) (layers_mono (h.init.upto hi))
  have act : ∀ u ∈ (joinStages A V S).moves, Admissible S (layers S) u := by
    rintro u (hu|⟨i,hi,hu⟩)
    · exact (h.beginAt.act hu).mono (empty_subset _) (layers_mono (empty_subset _))
    · exact ((h.good _ hi).act hu).mono (h.init.upto hi) (layers_mono (h.init.upto hi))
  refine ⟨fun {_} => cl _,fun {_} => act _,⟨Or.inl h.beginAt.group.one,?_,?_⟩,?_,?_,?_,
    local_powers cl (fun J _ => h.compare ⟨k,hk⟩ J)⟩
  · rintro u (hu|⟨i,hi,hu⟩)
    · exact Or.inl (h.beginAt.group.rev hu)
    · exact Or.inr ⟨i,hi,(h.good _ hi).group.rev hu⟩
  · intro u v hu hv
    obtain ⟨i,hi,_,_,inc,_⟩ := h.finite hk finite_empty (empty_subset _)
      ((finite_singleton v).insert u) (insert_subset hu (singleton_subset_iff.mpr hv))
      finite_empty (empty_subset _)
    exact Or.inr ⟨_,hi,(h.good _ hi).group.mul (inc (mem_insert _ _)) (inc (Or.inr rfl))⟩
  · intro u t hu ht
    obtain ⟨i,hi,_,f,g,_⟩ := h.finite hk (finite_singleton t) (singleton_subset_iff.mpr ht)
      (finite_singleton u) (singleton_subset_iff.mpr hu) finite_empty (empty_subset _)
    exact Or.inr ⟨i,hi,(h.good _ hi).closed (g rfl) (f rfl)⟩
  · intro x y hx hy ne p
    have ix : {i | x.lab i ≠ none} ⊆ S := fun i e => by_contra fun out => e (hx i out)
    have iy : {i | y.lab i ≠ none} ⊆ S := fun i e => by_contra fun out => e (hy i out)
    obtain ⟨i,hi,_,_,_,sub⟩ := h.finite hk finite_empty (empty_subset _)
      finite_empty (empty_subset _) (x.fin.union y.fin) (union_subset ix iy)
    have sx : On (Iic i) x := fun j hj => by_contra fun e => hj (sub (Or.inl e))
    have sy : On (Iic i) y := fun j hj => by_contra fun e => hj (sub (Or.inr e))
    obtain ⟨q,pq,t,ht,sep⟩ := (h.good _ hi).sep _ _ sx sy ne p
    exact ⟨q,pq,t,Or.inr ⟨i,hi,ht⟩,sep⟩
  · intro a
    obtain ⟨t,ht,ok⟩ := h.beginAt.tri a
    exact ⟨t,Or.inl ht,ok⟩

end TT.History
