import TorontoIndependence.Models.PIsolated

/-!
# Two disjoint internal injections avoiding the isolated set
-/
namespace Inner
open Sets Text Constructible.Model Constructible.ContinuumFormula
noncomputable section
variable {X N I Y w f : K}

theorem slice (h : Inj w (prod X X) N) {a : K} (m : a ∈ X) :
    ∃ f : K, Inj f X N ∧ ∀ x y, Edge f x y → Edge w (op a x) y := by
  obtain ⟨f,b,t⟩ := relation X N ![w,a]
    (fun l x y => ex fun r p => ordered p (r (l 1)) (r x) ⊓ edge (r (l 0)) p (r y))
    (fun x y => Edge w (op a x) y) (by intro t x y; simp [ordered_eq])
  have p : ∀ x y, Edge f x y → Edge w (op a x) y := fun x y k => ((t x y).mp k).2.2
  refine ⟨f,make_inj b ?_ ?_ ?_,p⟩
  · intro x k
    obtain ⟨y,n,e⟩ := h.get (op_mem.mpr ⟨m,k⟩)
    exact ⟨_,n,(t _ _).mpr ⟨k,n,e⟩⟩
  · exact fun _ _ _ u v => h.fun_eq (p _ _ u) (p _ _ v)
  · exact fun _ _ _ u v => (op_inj.mp (h.inj_eq (p _ _ u) (p _ _ v))).2

theorem codomain (h : Inj f X N) (r : ∀ x y, Edge f x y → y ∈ Y) : Le X Y := by
  have b : IsGraphBetween lCarrierMem f X Y := by
    intro t m
    obtain ⟨x,i,y,_,e⟩ := h.1 t m
    exact ⟨x,i,y,r x y ⟨t,m,ordered_iff.mpr e⟩,e⟩
  refine ⟨f,make_inj b ?_ (fun _ _ _ => h.fun_eq) (fun _ _ _ => h.inj_eq)⟩
  intro x m
  obtain ⟨y,_,e⟩ := h.get m
  exact ⟨y,r x y e,e⟩

theorem parallel (a : Big X) (n : ¬ Le X I) :
    ∃ N l r : K, IsSub N X ∧ (∀ z : K, z ∈ N → z ∉ I) ∧
      Inj l X N ∧ Inj r X N ∧ (∀ x y z, Edge l x z → ¬ Edge r y z) := by
  obtain ⟨N,t⟩ := difference X I
  have k : Le X N := (split a (a := I) (b := N) fun z m =>
    (Classical.em (z ∈ I)).imp_right fun i => (t z).mpr ⟨m,i⟩).resolve_left n
  obtain ⟨w,h⟩ := (square a).trans_lCarrier k
  obtain ⟨u,m,v,q,e⟩ := a.nontrivial
  obtain ⟨l,i,p⟩ := slice h m
  obtain ⟨r,j,s⟩ := slice h q
  exact ⟨N,l,r,fun z b => ((t z).mp b).1,fun z b => ((t z).mp b).2,i,j,
    fun x y z b c => e (op_inj.mp (Inj.inj_eq h (p x z b) (s y z c))).1⟩

end
end Inner
