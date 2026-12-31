import TorontoIndependence.Forcing.TLevels

/-!
# Pulling ranks back to a stage with additional labels

Only the one-coordinate transport statement is needed. Conditions in
the approximating family fix the ordinal's membership and rank, using
solely the old factors.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT
variable {I : Type 1} {S N : Set I} {D E : Set (Layer I)}
variable {T U : Scene I} {Y : Subname I} {r : Level I}

def tier (D : Set (Layer I)) (Y : Subname I) (r : Level I) (b : Rk) : Set (Sample I Unit) :=
  {d | Over D d.1 ∧ ∃ a, d.2 () = root a ∧ Holds d.1 (Y a) true ∧ Holds d.1 (r (root a)) b}

theorem tier.avail (S : Set I) (D : Set (Layer I)) (Y : Subname I) (r : Level I) (b : Rk) :
    Available S D (tier D Y r b) := by
  rintro d ⟨ov,a,e,_⟩
  refine ⟨ov,?_⟩
  rintro ⟨⟩
  rw [e]
  exact on_root _ _

theorem Ranked.sample (hr : Ranked S D T Y r) (hy : Large D Y)
    {x : Pt I} (hx : On S x) {p : Q I} (fx : FixedAt p (r x)) {b : Rk} (lt : b < r x p) :
    Approx T p (tier D Y r b) (fun _ => x) (fun _ _ => True) := by
  intro q pq F inc fin K _ _ L fl
  obtain ⟨a,avoid,u,qu,yes,rank,agree⟩ := hr.lower _ hx _ (fx.mono pq) _
    (lt.trans_eq (fx _ pq).symm) F inc fin L fl
  exact ⟨(res D u,fun _ => root a),⟨res_over _ _,a,rfl, (hy.reads a).uses.restrict yes,
    (hr.reads _).uses.restrict rank⟩,u,qu,res_le _ _,fun _ h _ => agree _ h,fun _ => avoid,
    fun _ _ _ _ ne => (ne trivial).elim⟩

theorem Ranked.lift (hr : Ranked S D T Y r) (hy : Large D Y) (h : Space N E U)
    (sn : S ⊆ N) (de : D ⊆ E) (old : Space S D T) (ext : T.tests ⊆ U.tests)
    (tr : Transports S D T N U) :
    Ranked N E U Y (fun x => r (cut S x)) := by
  refine ⟨fun x => (hr.reads _).mono de,?_,?_⟩
  · intro x hx p
    obtain ⟨q,pq,fq,F,inc,fin,up⟩ := hr.upper (cut S x) (on_cut _ _) p
    obtain ⟨v,qv,B,ib,fb,sep⟩ := h.distinguish ((finite_singleton (cut S x)).insert x)
      (fun y hy' => by
        rcases hy' with rfl|hy'
        · exact hx
        · rw [mem_singleton_iff.mp hy']
          exact (on_cut _ _).mono sn) q
    refine ⟨v,pq.trans qv,fq.mono qv,F ∪ B,union_subset (inc.trans ext) ib,fin.union fb,?_⟩
    intro a ne u vu yes fix hit
    dsimp only at fix ⊢
    rw [cut_root] at fix ⊢
    have diff : root a ≠ cut S x := by
      intro eq
      exact ne (sep _ vu _ (Or.inr eq) _ (Or.inl rfl)
        ((hit _ le_rfl).sub subset_union_right))
    have lo := up a diff u (qv.trans vu) yes fix (by
      intro w uw t ht
      exact (hit w uw _ (Or.inl ht)).trans ((old.cl (inc ht)).crop w x).symm)
    exact lo.trans_eq (fq _ qv).symm
  · intro x hx p fx b lt F inc fin L fl
    have ap := hr.sample hy (on_cut S x) fx lt
    have hit := tr Unit _ (tier.avail _ _ _ _ _) (fun _ => x) (fun _ => hx) (fun _ _ => True)
      (fun _ _ _ _ _ _ => rfl) p ap
    obtain ⟨d,⟨_,a,e,yes,rank⟩,q,pq,dq,cell,avoid,_⟩ :=
      hit p le_rfl F inc fin ∅ (empty_subset _) finite_empty L fl
    refine ⟨a,e ▸ avoid (),q,pq,yes.mono dq,?_,?_⟩
    · simpa only [cut_root] using rank.mono dq
    · intro v qv
      exact e ▸ cell v qv ()

end TT
