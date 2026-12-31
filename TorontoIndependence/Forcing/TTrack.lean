import TorontoIndependence.Forcing.TRaw
import TorontoIndependence.Forcing.TFill

/-!
# Realizing the endpoints of a matching

The source is side false, the target side true. The finite graph at
p consists precisely of those raw pairs whose actual endpoints are
already decided. Resolving all endpoints is dense and needs no new
entry of the current matching table.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT

def side {I : Type 1} (Y : Subname I) (d : Bool) : Subname I :=
  if d then Y else fun _ _ => true

structure Pairing (I : Type 1) where
  S : Set I
  D : Set (Layer I)
  i : I
  T : Scene I
  Y : Subname I
  c : Bool → Classes I
  n : Bool → Addressing I
  old : Space S D T
  off : jump i ∉ D
  blocks : ∀ d, Partition S D T (side Y d) (c d)
  index : ∀ d, Numbering S D (c d) (n d)

namespace Pairing
variable {I : Type 1} (M : Pairing I) {p q v : Q I} {x y : Pt I}
variable {d : Bool} {a b : Address I}

def Related (p : Q I) (d : Bool) (x y : Pt I) :=
  On M.S x ∧ On M.S y ∧ ∃ a b, Edge (raw M.i p) d a b ∧
    Holds p (M.n d x) a ∧ Holds p (M.n (!d) y) b

def graph (p : Q I) : Reln (Pt I) := {e | M.Related p false e.1 e.2}

theorem graph_iff : Edge (M.graph p) d x y ↔ M.Related p d x y := by
  cases d
  · rfl
  · constructor <;> rintro ⟨h,k,a,b,e,ha,hb⟩ <;> exact ⟨k,h,b,a,e.rev,hb,ha⟩

variable {M}
theorem app (e : Edge (M.graph p) d x y) :
    On M.S x ∧ On M.S y ∧ Edge (raw M.i p) d (M.n d x p) (M.n (!d) y p) ∧
      FixedAt p (M.n d x) ∧ FixedAt p (M.n (!d) y) := by
  obtain ⟨u,v,a,b,r,ha,hb⟩ := M.graph_iff.mp e
  exact ⟨u,v,ha.now.symm ▸ hb.now.symm ▸ r,ha.fixed,hb.fixed⟩

theorem same_rank (e : Edge (M.graph p) d x y) :
    M.c d x p = M.c (!d) y p ∧ FixedAt p (M.c d x) ∧ FixedAt p (M.c (!d) y) := by
  obtain ⟨_,_,raw',a,b⟩ := app e
  have eq := raw.within raw'
  rw [(M.index d).first,(M.index (!d)).first] at eq
  exact ⟨eq,(M.index d).code a,(M.index (!d)).code b⟩

variable (M)
theorem graph_mono (le : p ≤ q) : M.graph p ⊆ M.graph q := by
  rintro ⟨x,y⟩ ⟨sx,sy,a,b,e,ha,hb⟩
  exact ⟨sx,sy,a,b,e.mono (raw.mono _ le),ha.mono le,hb.mono le⟩

theorem graph_fin (p : Q I) : (M.graph p).Finite := by
  let f := fun t : Pt I × Pt I => (M.n false t.1 p,M.n true t.2 p)
  have incl : MapsTo f (M.graph p) (raw M.i p) := by
    rintro ⟨x,y⟩ e
    exact (app (d := false) (x := x) (y := y) e).2.2.1
  apply (raw.finite _ _).of_injOn incl
  rintro ⟨x,y⟩ e ⟨a,b⟩ k eq
  obtain ⟨sx,sy,_,fx,fy⟩ := app (d := false) (x := x) (y := y) e
  obtain ⟨sa,sb,_,fa,fb⟩ := app (d := false) (x := a) (y := b) k
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
  exact Prod.ext ((M.index false).one _ _ sx sa p _ fx (fun u pu => (fa u pu).trans e₁.symm))
    ((M.index true).one _ _ sy sb p _ fy (fun u pu => (fb u pu).trans e₂.symm))

theorem valid (p : Q I) : Valid univ (M.graph p) := by
  refine ⟨M.graph_fin _,subset_univ _,?_⟩
  intro d x y z e k
  obtain ⟨_,sy,t,_,fy⟩ := app e
  obtain ⟨_,sz,u,_,fz⟩ := app k
  have eq := raw.uniq t u
  exact (M.index (!d)).one _ _ sy sz p _ fy (fun v pv => (fz v pv).trans eq.symm)

def Resolved (p : Q I) :=
  ∀ ⦃d a b⦄, Edge (raw M.i p) d a b → ∃ x, On M.S x ∧ Holds p (M.n d x) a

theorem old_inc : M.D ⊆ ({jump M.i} : Set (Layer I))ᶜ := res_excl M.off

theorem resolve_addr (p : Q I) (d : Bool) (a : Address I) :
    ∃ q ≥ p, raw M.i q = raw M.i p ∧ ∃ x, On M.S x ∧ Holds q (M.n d x) a := by
  obtain ⟨u,pu,x,sx,hx⟩ := (M.index d).onto p a
  obtain ⟨q,pq,e,k⟩ := attach ((res_le M.D p).trans pu)
  have mem : jump M.i ∈ M.Dᶜ := M.off
  have eq : raw M.i q = raw M.i p := by rw [← raw.restricted mem q,k,raw.restricted mem]
  exact ⟨q,pq,eq,x,sx,(((M.index d).reads x).uses.restrict hx).mono
    (by rw [← e]; exact res_le _ _)⟩

theorem resolve (p : Q I) : ∃ q ≥ p, raw M.i q = raw M.i p ∧ M.Resolved q := by
  classical
  let Z := {z : Bool × Address I | ∃ y, Edge (raw M.i p) z.1 z.2 y}
  have fz : Z.Finite := (finite_univ.prod (ends_fin (raw.finite M.i p))).subset
    (fun _ h => ⟨mem_univ _,h.choose_spec.start⟩)
  have aux : ∀ F : Set (Bool × Address I), F.Finite →
      ∃ q ≥ p, raw M.i q = raw M.i p ∧ ∀ t ∈ F, ∃ x, On M.S x ∧ Holds q (M.n t.1 x) t.2 := by
    intro F ff
    induction F,ff using Set.Finite.induction_on with
    | empty => exact ⟨_,le_rfl,rfl,by simp⟩
    | @insert t F _ _ ih =>
      obtain ⟨u,pu,eu,all⟩ := ih
      obtain ⟨q,uq,eq,x,sx,hx⟩ := M.resolve_addr u t.1 t.2
      refine ⟨q,pu.trans uq,eq.trans eu,?_⟩
      rintro z (rfl|hz)
      · exact ⟨_,sx,hx⟩
      obtain ⟨y,sy,hy⟩ := all z hz
      exact ⟨y,sy,hy.mono uq⟩
  obtain ⟨q,pq,eq,all⟩ := aux Z fz
  refine ⟨q,pq,eq,?_⟩
  intro d a b e
  exact all (d,a) ⟨b,eq ▸ e⟩

variable {M}
theorem Resolved.mono (hp : M.Resolved p) (pq : p ≤ q)
    (eq : raw M.i q = raw M.i p) : M.Resolved q := by
  intro d a b e
  obtain ⟨x,hx,h⟩ := hp (d := d) (a := a) (b := b) (eq ▸ e)
  exact ⟨x,hx,h.mono pq⟩

theorem Resolved.readback (hp : M.Resolved p) (pq : p ≤ q)
    (e : Edge (M.graph q) d x y)
    (he : Edge (raw M.i p) d (M.n d x q) (M.n (!d) y q)) :
    Edge (M.graph p) d x y := by
  obtain ⟨sx,sy,_,fx,fy⟩ := app e
  obtain ⟨a,sa,ha⟩ := hp he
  obtain ⟨b,sb,hb⟩ := hp he.rev
  have ex := (M.index d).one x a sx sa q _ fx (ha.mono pq)
  have ey := (M.index (!d)).one y b sy sb q _ fy (hb.mono pq)
  exact M.graph_iff.mpr ⟨sx,sy,_,_,he,ex.symm ▸ ha,ey.symm ▸ hb⟩

theorem Resolved.graph_eq (hp : M.Resolved p) (pq : p ≤ q)
    (eq : raw M.i q = raw M.i p) : M.graph q = M.graph p := by
  refine Subset.antisymm ?_ (M.graph_mono pq)
  rintro ⟨x,y⟩ e
  exact hp.readback pq (x := x) (y := y) (d := false) e
    (eq ▸ (app (d := false) (x := x) (y := y) e).2.2.1)

theorem Resolved.trim (hp : M.Resolved p) (hq : M.Resolved q)
    (pv : p ≤ v) (qv : q ≤ v) :
    ∃ u, p ≤ u ∧ q ≤ u ∧ res {jump M.i}ᶜ v ≤ u ∧ M.Resolved u ∧
      M.graph u = M.graph p ∪ M.graph q := by
  obtain ⟨u,pu,qu,vu,eq⟩ := raw.trim pv qv M.i
  refine ⟨u,pu,qu,vu,?_,Subset.antisymm ?_ (union_subset (M.graph_mono pu) (M.graph_mono qu))⟩
  · intro d a b e
    rw [eq] at e
    rcases (show Edge (raw M.i p) d a b ∨ Edge (raw M.i q) d a b from e) with h|h
    · obtain ⟨x,hx,h⟩ := hp h
      exact ⟨x,hx,h.mono pu⟩
    · obtain ⟨x,hx,h⟩ := hq h
      exact ⟨x,hx,h.mono qu⟩
  · rintro ⟨x,y⟩ e
    have k : Edge (M.graph u) false x y := e
    have r := (app k).2.2.1
    rw [eq] at r
    rcases r with r|r
    · exact Or.inl (hp.readback pu k r)
    · exact Or.inr (hq.readback qu k r)

end Pairing
end TT
