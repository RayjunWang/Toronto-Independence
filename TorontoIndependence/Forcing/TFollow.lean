import TorontoIndependence.Forcing.TGuide

/-!
# Extending one step near the reference graph

The depth is the remaining word length. All previous edges must
approximate a reference edge at this depth. Each fresh partner is
chosen in the appropriate block, with a finite set of exclusions.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT

variable {I : Type 1} {J : Type} {p q u v : Q I} {K : Set (Move I)} {F B : Set (Test I)}
variable {x y a b : Pt I} {n m : ℕ} {d : Bool}

def watch (K : Set (Move I)) (F : Set (Test I)) (n : ℕ) : Set (Test I) :=
  (fun t : Move I × Test I => pull t.1 t.2) '' (words K n ×ˢ F)

theorem watch_fin (fk : K.Finite) (ff : F.Finite) (n : ℕ) : (watch K F n).Finite :=
  ((words.fin fk n).prod ff).image _

theorem watch_inc {S : Set I} {D : Set (Layer I)} {T : Scene I} (h : Space S D T)
    (ik : K ⊆ T.moves) (inc : F ⊆ T.tests) (n : ℕ) : watch K F n ⊆ T.tests := by
  rintro _ ⟨⟨w,t⟩,⟨hw,ht⟩,rfl⟩
  exact h.closed (words.group h.group ik n hw) (inc ht)

def Near (K : Set (Move I)) (F : Set (Test I)) (n : ℕ) (u : Q I) (x a : Pt I) :=
  Above u fun s => Cell (watch K F n) s x a

namespace Near

theorem mono (h : Near K F n u x a) (uv : u ≤ v) : Near K F n v x a :=
  Above.mono h uv
theorem down (h : Near K F n u x a) (le : m ≤ n) : Near K F m u x a := by
  intro s us t ht
  obtain ⟨⟨w,f⟩,⟨hw,hf⟩,rfl⟩ := ht
  exact h s us _ (mem_image_of_mem _ (show (w,f) ∈ words K n ×ˢ F from
    ⟨words.longer _ le hw,hf⟩))
theorem base (h : Near K F n u x a) : Above u (fun s => Cell F s x a) :=
  fun s us t ht => h s us _ (mem_image_of_mem _
    (show (unitMove I,t) ∈ words K n ×ˢ F from ⟨words.one _ _,ht⟩))
theorem move {g : Move I} (h : Near K F (n+1) u x a) (hg : g ∈ K) (s : Q I) (us : u ≤ s) :
    Cell (watch K F n) s (g s x) (g s a) := by
  rintro _ ⟨⟨w,t⟩,⟨hw,ht⟩,rfl⟩
  have mem : thenDo g w ∈ words K (n+1) := by
    rw [Nat.add_comm]
    exact words.compose (words.single hg) hw
  exact h _ us _ (mem_image_of_mem _ (show (thenDo g w,t) ∈ words K (n+1) ×ˢ F from ⟨mem,ht⟩))

end Near

namespace Pairing
variable {M : Pairing I} {z : Tuple I J} {c : J → J → Prop}

structure Follows (M : Pairing I) (p : Q I) (K : Set (Move I)) (F : Set (Test I))
    (z : Tuple I J) (c : J → J → Prop) (m n : ℕ) (u : Q I) : Prop where
  le : p ≤ u
  ok : M.Resolved u
  shield : Shield K m z c (M.graph u) u
  near : ∀ ⦃d x y⦄, Edge (M.graph u) d x y →
    ∃ a b, Edge (M.graph p) d a b ∧ Near K F n u x a ∧ Near K F n u y b

theorem Follows.down (h : M.Follows p K F z c m (n+1) u) :
    M.Follows p K F z c m n u := by
  refine ⟨h.le,h.ok,h.shield,?_⟩
  intro d x y e
  obtain ⟨a,b,ab,ax,by'⟩ := h.near e
  exact ⟨a,b,ab,ax.down (Nat.le_succ _),by'.down (Nat.le_succ _)⟩

theorem Follows.mono (h : M.Follows p K F z c m n u) (uv : u ≤ v)
    (eq : raw M.i v = raw M.i u) : M.Follows p K F z c m n v := by
  have same := h.ok.graph_eq uv eq
  refine ⟨h.le.trans uv,h.ok.mono uv eq,by rw [same]; exact h.shield.mono uv,?_⟩
  intro d x y e
  obtain ⟨a,b,ab,ax,by'⟩ := h.near (d := d) (x := x) (y := y) (same ▸ e)
  exact ⟨a,b,ab,ax.mono uv,by'.mono uv⟩

theorem Follows.partner (h : M.Follows p K F z c m n u) (g : M.Guide p q B F)
    (qu : q ≤ u) (ab : Edge (M.graph p) d a b) (xa : Near K F n u x a)
    (xy : Edge (M.graph u) d x y) : Near K F n u y b := by
  obtain ⟨a',b',e,l,t⟩ := h.near xy
  have eq := g.sep _ qu _ ab.start _ e.start ((xa.base.now.symm).trans l.base.now)
  subst a'
  exact (M.valid p).uniq e ab ▸ t

theorem Follows.one [Finite J] (h : M.Follows p K F z c m n u) (g : M.Guide p q B F)
    (qu : q ≤ u) (ik : K ⊆ M.T.moves) (fk : K.Finite) (ab : Edge (M.graph p) d a b)
    (sx : On M.S x) (xa : Near K F n u x a) :
    ∃ v ≥ u, M.Follows p K F z c m n v ∧ ∃ y, Edge (M.graph v) d x y := by
  by_cases e : ∃ y, Edge (M.graph u) d x y
  · exact ⟨u,le_rfl,h,e⟩
  have ne : x ≠ a := fun eq => e ⟨b,eq.symm ▸ ab.mono (M.graph_mono h.le)⟩
  let Z := ends (M.graph u) ∪ range z
  have fz : Z.Finite := (ends_fin (M.graph_fin u)).union (finite_range _)
  obtain ⟨t,ut,L,fl,avoid⟩ := seclude M.old ik fk m fz u
  obtain ⟨w,tw,fx⟩ := ((M.blocks d).reads x).stable t
  have uw := ut.trans tw
  have high := g.high _ ab.start d x sx ne w (qu.trans uw) fx (xa.base.mono uw)
  have ref := ab.mono (M.graph_mono (h.le.trans uw))
  rw [(same_rank ref).1] at high
  have wf := watch_fin fk g.fin n
  have wi := watch_inc M.old ik g.inc n
  obtain ⟨y,sy,free,r,wr,fy,close⟩ := (M.blocks (!d)).rich b (app ref).2.1 w
    (same_rank ref).2.2 _ high _ wi wf (L ∪ ends (M.graph u))
    (fl.union (ends_fin (M.graph_fin _)))
  obtain ⟨l,ul,eq,rl⟩ := M.adjust (uw.trans wr)
  have lstate := h.mono ul eq
  have wl := (res_mono M.D wr).trans rl
  have hl := h.ok.graph_eq ul eq
  have vx : Holds l (M.c d x) (M.c d x w) :=
    (((M.blocks d).reads x).uses.restrict fx).mono wl
  have vy := (((M.blocks (!d)).reads y).uses.restrict fy).mono rl
  obtain ⟨v,lv,hv,add⟩ := lstate.ok.insert sx sy vx vy (by rw [hl]; exact e)
    (by rw [hl]; exact fun m' => free (Or.inr m'))
  rw [hl] at add
  have uv := ul.trans lv
  have sep : Secluded K m y Z v :=
    fun s vs => avoid y (fun e => free (Or.inl e)) s
      ((res_mono M.D tw).trans (wl.trans (lv.trans vs)))
  have yb : Near K F n v y b := ((M.old.obs wi _ _).force close).mono (rl.trans lv)
  refine ⟨v,uv,⟨h.le.trans uv,hv,?_,?_⟩,y,by rw [add]; exact mem_insert _ _⟩
  · rw [add]
    exact (h.shield.mono uv).add sep d x
  · intro f r s e'
    rw [add] at e'
    rcases edge_insert e' with old|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · obtain ⟨a',b',edge,la,lb⟩ := h.near old
      exact ⟨a',b',edge,la.mono uv,lb.mono uv⟩
    · exact ⟨a,b,ab,xa.mono uv,yb⟩
    · exact ⟨b,a,ab.rev,yb,xa.mono uv⟩

end Pairing
end TT
