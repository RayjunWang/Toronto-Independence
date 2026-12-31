import TorontoIndependence.Models.PSize

/-!
# Internal injections and the GCH bound for traces of maps
-/
namespace Inner
open Constructible.Model Constructible.ContinuumFormula
open Sets
noncomputable section
variable {a b c d x y f : K}

theorem full (s : IsSub b a) (h : Le a b) : Sets.Equinumerous a b := by
  obtain ⟨g,k,j,w⟩ := injects_antisymm_lCarrier h (sub_le s)
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro t m
    obtain ⟨x,v,y,n,u⟩ := k t m
    exact ⟨x,y,v,n,ordered_iff.mpr u⟩
  · intro x m
    obtain ⟨y,n,q,_⟩ := j x m
    exact ⟨_,n,edge_iff.mpr q⟩
  · intro y n
    obtain ⟨x,m,q,_⟩ := w y n
    exact ⟨_,m,edge_iff.mpr q⟩
  · intro x y z e i
    obtain ⟨m,n⟩ := k.graphValue_mem_lCarrier (edge_iff.mp e)
    have v := (k.graphValue_mem_lCarrier (edge_iff.mp i)).2
    obtain ⟨u,_,_,q⟩ := j x m
    exact (q y n (edge_iff.mp e)).trans (q z v (edge_iff.mp i)).symm
  · intro x y z e i
    obtain ⟨m,n⟩ := k.graphValue_mem_lCarrier (edge_iff.mp e)
    have v := (k.graphValue_mem_lCarrier (edge_iff.mp i)).1
    obtain ⟨u,_,_,q⟩ := w z n
    exact (q x m (edge_iff.mp e)).trans (q y v (edge_iff.mp i)).symm

theorem Inj.mem (h : Inj f a b) (e : Edge f x y) : x ∈ a ∧ y ∈ b :=
  h.1.graphValue_mem_lCarrier (edge_iff.mp e)

theorem Inj.get (h : Inj f a b) (m : x ∈ a) : ∃ y, y ∈ b ∧ Edge f x y := by
  obtain ⟨y,n,e,_⟩ := h.2.1 x m
  exact ⟨_,n,edge_iff.mpr e⟩

theorem Inj.fun_eq (h : Inj f a b) (u : Edge f x c) (v : Edge f x d) : c = d := by
  obtain ⟨m,n⟩ := h.mem u
  obtain ⟨z,_,_,w⟩ := h.2.1 x m
  exact (w c n (edge_iff.mp u)).trans (w d (h.mem v).2 (edge_iff.mp v)).symm

theorem Inj.inj_eq (h : Inj f a b) (u : Edge f x c) (v : Edge f y c) : x = y := by
  obtain ⟨m,n⟩ := h.mem u
  exact h.2.2 _ n y (h.mem v).1 (edge_iff.mp v) x m (edge_iff.mp u)

theorem make_inj (between : IsGraphBetween lCarrierMem f a b)
    (all : ∀ x, x ∈ a → ∃ y, y ∈ b ∧ Edge f x y)
    (single : ∀ x y z, Edge f x y → Edge f x z → y = z)
    (inj : ∀ x y z, Edge f x z → Edge f y z → x = y) : Inj f a b := by
  refine ⟨between,?_,?_⟩
  · intro x m
    obtain ⟨y,n,k⟩ := all x m
    exact ⟨y,n,edge_iff.mp k,fun _ _ i => single _ _ _ (edge_iff.mpr i) k⟩
  · intro z _ x _ h y _ g
    exact inj _ _ _ (edge_iff.mpr g) (edge_iff.mpr h)

/-- P(k) injects into X whenever k is an infinite internal cardinal
strictly smaller than the internal cardinal of X. -/
theorem power_bound (k : Card a) (h : Big a) (n : ¬ Le x a) :
    ∃ P : K, (∀ z : K, z ∈ P ↔ IsSub z a) ∧ Le P x := by
  obtain ⟨w,q,_,g⟩ := (modelsGCH_lCarrier :
    ModelsGCH (A := K) lCarrierMem)
  have sub : IsSub w a := fun z m => atLeastOmega k h z (q.2 _ omegaLCarrier_isOmega.1 _ m)
  obtain ⟨d,P,⟨_,dcard,ad,gap⟩,pc,eq⟩ := g a ⟨k,sub⟩
  obtain ⟨b,bc,t⟩ := represent x
  have lt : a ∈ b := by
    rcases compare k bc with r|r|r
    · exact r
    · subst b
      exact False.elim (n t.injects)
    · exact False.elim (n (t.injects.trans_lCarrier (lt_le k r)))
  have db : Le d b := by
    rcases compare dcard bc with r|r|r
    · exact lt_le bc r
    · subst b; exact refl _
    · exact False.elim (gap ⟨b,bc,lt,r⟩)
  exact ⟨P,pc,(eq.injects.trans_lCarrier db).trans_lCarrier t.symm_lCarrier.injects⟩

/-- A set of labels for every subset of the square of the isolated set. -/
theorem code_space (h : Big a) (n : ¬ Le x a) :
    ∃ k P j f : K, (∀ z : K, z ∈ P ↔ IsSub z k) ∧ Inj j (prod a a) k ∧ Inj f P x := by
  obtain ⟨k,c,w⟩ := represent a
  obtain ⟨P,m,f,hf⟩ := power_bound c (big_mono w.injects h)
    (fun t => n (t.trans_lCarrier w.symm_lCarrier.injects))
  obtain ⟨j,hj⟩ := (square h).trans_lCarrier w.injects
  exact ⟨k,P,j,f,m,hj,hf⟩

end
end Inner
