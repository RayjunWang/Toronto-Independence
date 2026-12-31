import TorontoIndependence.Forcing.TTrack

/-!
# Inserting an individual edge

First decide all the needed block numbers without changing the current
matching. Then add the required pair of indices. The resulting graph
has exactly one extra edge, in the prescribed orientation.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT.Pairing

variable {I : Type 1} {M : Pairing I} {p q v : Q I} {x y : Pt I} {d : Bool}

theorem adjust (M : Pairing I) (le : p ≤ q) :
    ∃ v ≥ p, raw M.i v = raw M.i p ∧ res M.D q ≤ v := by
  obtain ⟨v,pv,e,k⟩ := attach ((res_le M.D p).trans le)
  have mem : jump M.i ∈ M.Dᶜ := M.off
  exact ⟨v,pv,by rw [← raw.restricted mem v,k,raw.restricted mem],
    by rw [← e]; exact res_le _ _⟩

theorem Resolved.free (hp : M.Resolved p) (hx : On M.S x)
    (fix : FixedAt p (M.n d x)) (skip : ¬ ∃ y, Edge (M.graph p) d x y) :
    ¬ ∃ b, Edge (raw M.i p) d (M.n d x p) b := by
  rintro ⟨b,e⟩
  obtain ⟨y,sy,fy⟩ := hp e.rev
  exact skip ⟨y,M.graph_iff.mpr ⟨hx,sy,_,_,e,fix,fy⟩⟩

theorem Resolved.insertAt (hp : M.Resolved p) (sx : On M.S x) (sy : On M.S y)
    (fx : FixedAt p (M.n d x)) (fy : FixedAt p (M.n (!d) y))
    (same : M.c d x p = M.c (!d) y p)
    (fresh : ¬ ∃ z, Edge (M.graph p) d x z) (clear : ¬ ∃ z, Edge (M.graph p) (!d) y z) :
    ∃ q ≥ p, M.Resolved q ∧ M.graph q = insert (pair d x y) (M.graph p) := by
  have h := hp.free sx fx fresh
  have k := hp.free sy fy clear
  have eq : (M.n d x p).1 = (M.n (!d) y p).1 := by
    rw [(M.index _).first,(M.index _).first,same]
  obtain ⟨q,pq,t⟩ := raw.add eq h k
  have new : Edge (M.graph q) d x y := M.graph_iff.mpr
    ⟨sx,sy,_,_,(show Edge (raw M.i q) d (M.n d x p) (M.n (!d) y p) by
       rw [t]; exact mem_insert _ _),Holds.mono fx pq,Holds.mono fy pq⟩
  refine ⟨q,pq,?_,Subset.antisymm ?_ (insert_subset new (M.graph_mono pq))⟩
  · intro l a b e
    rw [t] at e
    rcases edge_insert e with old | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · obtain ⟨z,hz,w⟩ := hp old
      exact ⟨z,hz,w.mono pq⟩
    · exact ⟨x,sx,Holds.mono fx pq⟩
    · exact ⟨y,sy,Holds.mono fy pq⟩
  · have test : ∀ l a b, Edge (M.graph q) l a b →
        Edge (insert (pair d x y) (M.graph p)) l a b := by
      intro l a b he
      obtain ⟨sa,sb,e,fa,fb⟩ := app he
      rw [t] at e
      rcases edge_insert e with old | ⟨ld,e₁,_⟩ | ⟨ld,e₁,_⟩
      · exact Or.inr (hp.readback pq he old)
      · subst l
        have ax := (M.index d).one a x sa sx q _ (fun r qr => (fa r qr).trans e₁)
          (Holds.mono fx pq)
        subst a
        rw [(M.valid q).uniq he new]
        exact mem_insert _ _
      · subst l
        have ay := (M.index (!d)).one a y sa sy q _ (fun r qr => (fa r qr).trans e₁)
          (Holds.mono fy pq)
        subst a
        rw [(M.valid q).uniq he new.rev]
        exact (show Edge (insert (pair d x y) (M.graph p)) d x y from mem_insert _ _).rev
    rintro ⟨a,b⟩ e
    exact test false a b e

theorem Resolved.insert (hp : M.Resolved p) (sx : On M.S x) (sy : On M.S y)
    {b : Block I} (fx : Holds p (M.c d x) b) (fy : Holds p (M.c (!d) y) b)
    (fresh : ¬ ∃ z, Edge (M.graph p) d x z) (clear : y ∉ ends (M.graph p)) :
    ∃ q ≥ p, M.Resolved q ∧ M.graph q = insert (pair d x y) (M.graph p) := by
  obtain ⟨u,pu,hx⟩ := ((M.index d).reads x).stable p
  obtain ⟨w,uw,hy⟩ := ((M.index (!d)).reads y).stable u
  obtain ⟨v,pv,eq,wv⟩ := M.adjust (pu.trans uw)
  have ev := hp.graph_eq pv eq
  have nx := (((M.index d).reads x).uses.lower (hx.mono uw)).mono wv
  have ny := (((M.index (!d)).reads y).uses.lower hy).mono wv
  obtain ⟨q,vq,ready,new⟩ := (hp.mono pv eq).insertAt sx sy nx ny
    ((fx _ pv).trans (fy _ pv).symm) (by rw [ev]; exact fresh)
    (by rw [ev]; exact fun ⟨_,h⟩ => clear h.start)
  rw [ev] at new
  exact ⟨q,pv.trans vq,ready,new⟩

theorem total (M : Pairing I) (p : Q I) (d : Bool) (x : Pt I) (sx : On M.S x) :
    ∃ q ≥ p, ∃ y, Edge (M.graph q) d x y := by
  obtain ⟨q,pq,fx⟩ := ((M.blocks d).reads x).stable p
  obtain ⟨u,qu,_,hu⟩ := M.resolve q
  by_cases e : ∃ y, Edge (M.graph u) d x y
  · exact ⟨u,pq.trans qu,e⟩
  obtain ⟨y,sy,free,w,uw,fy⟩ :=
    (M.blocks (!d)).many (M.c d x q) u _ (ends_fin (M.graph_fin u))
  obtain ⟨v,uv,eq,wv⟩ := M.adjust uw
  have ev := hu.graph_eq uv eq
  have ny := (((M.blocks (!d)).reads y).uses.restrict fy).mono wv
  obtain ⟨r,vr,_,new⟩ := (hu.mono uv eq).insert sx sy (Holds.mono fx (qu.trans uv)) ny
    (by rw [ev]; exact e) (by rw [ev]; exact free)
  exact ⟨r,pq.trans (qu.trans (uv.trans vr)),y,by rw [new]; exact mem_insert _ _⟩

end TT.Pairing
