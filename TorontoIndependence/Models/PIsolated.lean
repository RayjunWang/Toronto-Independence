import TorontoIndependence.Models.PHome

/-!
# The isolated set is nonempty and dense
-/
namespace Inner
open Sets Text
noncomputable section
variable {X I Y T A : K}

theorem complement_iso (c : TorontoSpace X T) {u a : K}
    (m : a ∈ X) (n : a ∈ u) (v : u ∈ T)
    (d : ∀ x : K, x ∈ Y ↔ x ∈ X ∧ x ∉ u) (l : Le X Y) :
    ∃ x, Iso X T x := by
  obtain ⟨Z,r⟩ := cut X ![a,u] (fun i x => same x (i 0) ⊔ (belongs x (i 1)).not)
    (fun x => x = a ∨ x ∉ u) (by intro x; simp)
  have s : IsSub Z X := fun x h => ((r x).mp h).1
  have t : IsSub Y Z := by
    intro x h
    obtain ⟨b,w⟩ := (d x).mp h
    exact (r x).mpr ⟨b,Or.inr w⟩
  obtain ⟨g,k⟩ := c Z s (full s (l.trans_lCarrier (sub_le t)))
  have i : Iso Z T a := ⟨(r a).mpr ⟨m,Or.inl rfl⟩,u,v,n,
    fun x h j => ((r x).mp h).2.resolve_right (fun f => f j)⟩
  obtain ⟨x,q,e⟩ := k.onto a i.1
  exact ⟨x,iso_backward k i q e⟩

theorem isolated (s : Hausdorff X T) (c : TorontoSpace X T) (h : Big X) :
    ∃ x, Iso X T x := by
  obtain ⟨a,m,b,n,e⟩ := h.nontrivial
  obtain ⟨u,v,p,q,r,t,d⟩ := s a b m n e
  obtain ⟨A,k⟩ := difference X u
  obtain ⟨B,l⟩ := difference X v
  have cover : ∀ x : K, x ∈ X → x ∈ A ∨ x ∈ B := by
    intro x i
    by_cases j : x ∈ u
    · exact Or.inr ((l x).mpr ⟨i,d x j⟩)
    · exact Or.inl ((k x).mpr ⟨i,j⟩)
  exact (split h cover).elim (complement_iso c m r p k) (complement_iso c n t q l)

theorem closure_full (t : Sets.Topology X T) (s : Hausdorff X T)
    (c : TorontoSpace X T) (h : Big X) (i : Isolates I X T)
    (a : ∀ x : K, x ∈ A ↔ x ∈ X ∧ Near I T x) : Le X A := by
  classical
  obtain ⟨Y,b⟩ := difference X A
  have sub : IsSub Y X := fun x m => ((b x).mp m).1
  have o : Y ∈ T := by
    apply local_open t
    intro x m
    have k := (b x).mp m
    have fail : ¬ Near I T x := fun r => k.2 ((a x).mpr ⟨k.1,r⟩)
    unfold Near at fail
    push Not at fail
    obtain ⟨u,p,q,r⟩ := fail
    refine ⟨u,p,q,?_⟩
    intro z n
    refine (b z).mpr ⟨t.subsets u p z n,?_⟩
    intro g
    obtain ⟨w,j,d⟩ := ((a z).mp g).2 u p n
    exact r w j d
  have cover : ∀ x : K, x ∈ X → x ∈ A ∨ x ∈ Y := fun x m =>
    (Classical.em (x ∈ A)).imp_right fun n => (b x).mpr ⟨m,n⟩
  rcases split h cover with l|l
  · exact l
  obtain ⟨g,f⟩ := c Y sub (full sub l)
  obtain ⟨x,m⟩ := isolated s c h
  obtain ⟨y,n,e⟩ := f.total x m.1
  have r := (i y).mpr (iso_open t (iso_forward f m n e) o)
  have v : y ∈ A := (a y).mpr ⟨sub y n,fun _ _ q => ⟨y,r,q⟩⟩
  exact False.elim (((b y).mp n).2 v)

theorem dense_isolated (t : Sets.Topology X T) (s : Hausdorff X T)
    (c : TorontoSpace X T) (h : Big X) (i : Isolates I X T) : Dense I X T := by
  obtain ⟨A,a⟩ := closure_set X I T
  have sub : IsSub A X := fun x m => ((a x).mp m).1
  obtain ⟨g,f⟩ := c A sub (full sub (closure_full t s c h i a))
  intro x m u o k
  obtain ⟨y,n,e⟩ := f.total x m
  obtain ⟨v,p,d⟩ := f.openMap u o
  obtain ⟨z,j,r⟩ := ((a y).mp n).2 v p ((d x y m n e).mp k)
  have l := (i z).mp j
  have q : z ∈ A := (a z).mpr ⟨l.1,fun _ _ w => ⟨z,j,w⟩⟩
  obtain ⟨w,b,E⟩ := f.onto z q
  exact ⟨w,(i w).mpr (iso_backward f (iso_sub l sub q) b E),(d w z b q E).mpr r⟩

end
end Inner
