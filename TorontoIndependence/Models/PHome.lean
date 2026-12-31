import TorontoIndependence.Models.PTopology

/-!
# Restricting and transporting isolation inside the model
-/
namespace Inner
open Sets
noncomputable section
variable {X I Y T g k : K} {x y z : K}

theorem iso_sub (h : Iso X T x) (s : IsSub Y X) (m : x ∈ Y) : Iso Y T x := by
  obtain ⟨_,v,o,n,p⟩ := h
  exact ⟨m,v,o,n,fun y a b => p y (s y a) b⟩

theorem iso_open (t : Sets.Topology X T) (h : Iso Y T x) (s : Y ∈ T) : Iso X T x := by
  obtain ⟨m,v,o,n,p⟩ := h
  obtain ⟨w,b,c⟩ := t.inter Y v s o
  exact ⟨t.subsets _ s x m,w,b,(c x).mpr ⟨m,n⟩,
    fun y _ k => p y ((c y).mp k).1 ((c y).mp k).2⟩

theorem iso_forward (b : Homeomorphism X Y T g) (h : Iso X T x)
    (m : y ∈ Y) (e : Edge g x y) : Iso Y T y := by
  obtain ⟨a,u,o,n,i⟩ := h
  obtain ⟨v,t,c⟩ := b.openMap _ o
  refine ⟨m,v,t,(c x y a m e).mp n,?_⟩
  intro z s k
  obtain ⟨r,w,f⟩ := b.onto z s
  have eq := i r w ((c _ _ w s f).mpr k)
  subst r
  exact b.function _ _ _ f e

theorem iso_backward (b : Homeomorphism X Y T g) (h : Iso Y T y)
    (m : x ∈ X) (e : Edge g x y) : Iso X T x := by
  obtain ⟨a,v,o,n,i⟩ := h
  obtain ⟨u,t,c⟩ := b.continuous _ o
  refine ⟨m,u,t,(c x y m a e).mpr n,?_⟩
  intro z s k
  obtain ⟨r,w,f⟩ := b.total z s
  have eq := i r w ((c _ _ s w f).mp k)
  subst r
  exact b.injective _ _ _ f e

theorem isolated_small (t : Sets.Topology X T) (c : TorontoSpace X T)
    (d : ¬ Discrete X T) (i : Isolates I X T) : ¬ Le X I := by
  intro l
  have s : IsSub I X := fun x a => ((i x).mp a).1
  obtain ⟨g,b⟩ := c _ s (full s l)
  apply d
  apply discrete_of_isolated t
  intro x m
  obtain ⟨y,n,e⟩ := b.total _ m
  exact iso_backward b (iso_sub ((i _).mp n) s n) m e

theorem dense_image (i : Isolates I X T) (h : Dense I X T)
    (s : IsSub I Y) (q : IsSub Y X) (b : Homeomorphism X Y T g)
    (m : x ∈ I) (n : y ∈ Y) (e : Edge g x y) : y ∈ I := by
  obtain ⟨_,u,t,v,d⟩ := iso_forward b ((i x).mp m) n e
  obtain ⟨z,r,k⟩ := h y (q y n) u t v
  exact d z (s z r) k ▸ r

theorem all_in_range (b : Homeomorphism X Y T g) (e : Edge g x y) :
    x ∈ X ∧ y ∈ Y := by
  obtain ⟨t,m,d⟩ := e
  obtain ⟨u,v,a,k,q⟩ := b.pairs t m
  obtain ⟨rfl,rfl⟩ := op_inj.mp ((ordered_eq.mp d).symm.trans (ordered_eq.mp q))
  exact ⟨a,k⟩

end
end Inner
