import TorontoIndependence.Models.PParallel

/-!
# A trace on the isolated points determines the target

Coding a graph needs only separation on the smaller cardinal. No
choice of an external family of homeomorphisms is made.
-/
namespace Inner
open Sets Text
noncomputable section
variable {X I Y D T g h C k j : K}

def Trace (j g C : K) := ∀ p w : K, Edge j p w → (p ∈ g ↔ w ∈ C)

def traceFormula {α : Type} (j g C : α) : Sets.L.Formula α :=
  two fun l p w => edge (l j) p w ⟶ₛ (belongs p (l g) ↔ₛ belongs w (l C))

@[simp] theorem trace_read {α : Type} {v : α → K} {i a b : α} :
    (traceFormula i a b).Realize v ↔ Trace (v i) (v a) (v b) := by
  simp [traceFormula,two,Trace]

theorem trace_exists (r : Inj j (prod I I) k) (g : K) :
    ∃ C : K, IsSub C k ∧ Trace j g C := by
  obtain ⟨C,q⟩ := cut k ![g,j]
    (fun l w => ex fun t p => belongs p (t (l 0)) ⊓ edge (t (l 1)) p (t w))
    (fun w => ∃ p, p ∈ g ∧ Edge j p w) (by intro w; simp)
  refine ⟨C,fun w m => ((q w).mp m).1,?_⟩
  intro p w e
  refine ⟨fun m => (q w).mpr ⟨(r.mem e).2,p,m,e⟩,?_⟩
  intro m
  obtain ⟨_,a,n,v⟩ := (q w).mp m
  exact r.inj_eq v e ▸ n

theorem agree_on (r : Inj j (prod I I) k) (u : Trace j g C) (v : Trace j h C)
    {x y : K} (m : x ∈ I) (n : y ∈ I) (e : Edge g x y) : Edge h x y := by
  obtain ⟨a,_,t⟩ := r.get (op_mem.mpr ⟨m,n⟩)
  exact edge_op.mpr ((v _ _ t).mpr ((u _ _ t).mp (edge_op.mp e)))

theorem same_point (t : Sets.Topology X T) (s : Hausdorff X T) (d : Dense I X T)
    (ii : IsSub I X) (b : Homeomorphism X Y T g) (c : Homeomorphism X D T h)
    (u : IsSub Y X) (v : IsSub D X)
    (e : ∀ a z, a ∈ I → Edge g a z → Edge h a z)
    {x y w : K} (p : Edge g x y) (q : Edge h x w) : y = w := by
  obtain ⟨m,n⟩ := all_in_range b p
  have l := (all_in_range c q).2
  by_contra ne
  obtain ⟨a,f,i,j,o,r,A⟩ := s y w (u y n) (v w l) ne
  obtain ⟨P,hP,hp⟩ := b.continuous a i
  obtain ⟨Q,hQ,hq⟩ := c.continuous f j
  obtain ⟨W,hw,k⟩ := t.inter P Q hP hQ
  obtain ⟨z,mz,nz⟩ := d x m W hw ((k x).mpr ⟨(hp _ _ m n p).mpr o,(hq _ _ m l q).mpr r⟩)
  obtain ⟨z',m',p'⟩ := b.total z (ii z mz)
  have q' := e z z' mz p'
  have l' := (all_in_range c q').2
  exact A z' ((hp _ _ (ii z mz) m' p').mp ((k _).mp nz).1)
    ((hq _ _ (ii z mz) l' q').mp ((k _).mp nz).2)

theorem trace_range (t : Sets.Topology X T) (s : Hausdorff X T)
    (i : Isolates I X T) (d : Dense I X T)
    (a : IsSub I Y) (b : Homeomorphism X Y T g) (c : Homeomorphism X D T h)
    (u : IsSub Y X) (v : IsSub D X) (r : Inj j (prod I I) k)
    (pg : Trace j g C) (ph : Trace j h C) : IsSub D Y := by
  have ii : IsSub I X := fun x m => ((i x).mp m).1
  have agree : ∀ x y, x ∈ I → Edge g x y → Edge h x y := by
    intro x y m e
    have n := (all_in_range b e).2
    exact agree_on r pg ph m (dense_image i d a u b m n e) e
  intro w m
  obtain ⟨x,l,q⟩ := c.onto w m
  obtain ⟨y,n,p⟩ := b.total x l
  exact same_point t s d ii b c u v agree p q ▸ n

end
end Inner
