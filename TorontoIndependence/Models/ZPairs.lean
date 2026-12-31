import TorontoIndependence.Models.ZInduction

/-!
# Kuratowski ordered pairs and graphs
-/
namespace BV
open Sets
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

namespace Name
variable {p : B} {x y a b z g : Name B}

theorem inl (x y : Name B) (p : B) : p ≤ mem x (pair x y) := by
  rw [mem_pair]
  exact (eqR _ _).trans le_sup_left

theorem inr (x y : Name B) (p : B) : p ≤ mem y (pair x y) := by
  rw [mem_pair]
  exact (eqR _ _).trans le_sup_right

theorem shift_pair (h : p ≤ equal x a) (k : p ≤ equal y b) (m : p ≤ mem z (pair x y)) :
    p ≤ mem z (pair a b) := by
  rw [mem_pair] at m ⊢
  exact casesOr m (fun _ l e => (chain e (l.trans h)).trans le_sup_left)
    (fun _ l e => (chain e (l.trans k)).trans le_sup_right)

theorem pair_eq (h : p ≤ equal x a) (k : p ≤ equal y b) :
    p ≤ equal (pair x y) (pair a b) :=
  ext (fun _ _ l => shift_pair (l.trans h) (l.trans k))
      (fun _ _ l => shift_pair (sym (l.trans h)) (sym (l.trans k)))

def op (x y : Name B) := pair (pair x x) (pair x y)

theorem opI (h : p ≤ equal x a) (k : p ≤ equal y b) :
    p ≤ equal (op x y) (op a b) := pair_eq (pair_eq h h) (pair_eq h k)

theorem op_fst (h : p ≤ equal (op x y) (op a b)) : p ≤ equal x a := by
  have t := transport h (inl _ _ p)
  rw [op,mem_pair] at t
  have s : ∀ u, ∀ q ≤ equal (pair x x) (pair a u), q ≤ equal x a := by
    intro u q e
    have m := transport (sym e) (inl _ _ _)
    rw [mem_pair,sup_idem] at m
    exact sym m
  exact casesOr t (fun _ _ => s _ _) (fun _ _ => s _ _)

theorem op_right (h : p ≤ equal (op x y) (op a b)) : p ≤ equal y a ⊔ equal y b := by
  have t := transport h (inr _ _ p)
  rw [op,mem_pair] at t
  apply casesOr t
  · intro q _ e
    have m := transport e (inr _ _ _)
    rw [mem_pair,sup_idem] at m
    exact m.trans le_sup_left
  · intro q _ e
    exact (transport e (inr _ _ _)).trans_eq (mem_pair _ _ _)

theorem op_snd (h : p ≤ equal (op x y) (op a b)) : p ≤ equal y b := by
  apply casesOr (op_right h) _ (fun _ _ k => k)
  intro q l d
  apply casesOr (l.trans (op_right (sym h))) _ (fun _ _ k => sym k)
  intro r m e
  exact chain (m.trans d) (sym (chain e ((m.trans l).trans (op_fst h))))

theorem op_eq (x y a b : Name B) :
    equal (op x y) (op a b) = equal x a ⊓ equal y b :=
  le_antisymm (le_inf (op_fst le_rfl) (op_snd le_rfl)) (opI inf_le_left inf_le_right)

theorem Respects.op {f g : Name B → Name B} (F : Respects f) (G : Respects g) :
    Respects (fun x => Name.op (f x) (g x)) :=
  fun {_ _ _} e => opI (F e) (G e)

def edge (g x y : Name B) := mem (op x y) g

theorem Cong.edge {f g h : Name B → Name B} (F : Respects f) (G : Respects g)
    (H : Respects h) : Cong (fun x => Name.edge (f x) (g x) (h x)) :=
  Cong.mem (G.op H) F

theorem shift (u : p ≤ equal x a) (v : p ≤ equal y b) (m : p ≤ edge g x y) :
    p ≤ edge g a b := move (opI u v) m

end Name
open Name
namespace Ultra
variable (U : Ultra B)

theorem uniq_pair {x y t u : U.World} (h : Pair t x y) (k : Pair u x y) : t = u :=
  U.world_ext fun z => (h z).trans (k z).symm

theorem uniq_ordered {x y t u : U.World} (h : Ordered t x y) (k : Ordered u x y) : t = u := by
  obtain ⟨a,b,ha,hb,ht⟩ := h
  obtain ⟨c,d,hc,hd,hu⟩ := k
  cases U.uniq_pair ha hc
  cases U.uniq_pair hb hd
  exact U.uniq_pair ht hu

theorem ordered (x y : Name B) : Ordered (U.read (op x y)) (U.read x) (U.read y) :=
  ⟨_,_,U.pair_world _ _,U.pair_world _ _,U.pair_world _ _⟩

theorem edge_iff {g x y : Name B} :
    U.yes (edge g x y) ↔ Edge (U.read g) (U.read x) (U.read y) := by
  refine ⟨fun h => ⟨_,U.belongs.mpr h,U.ordered _ _⟩,?_⟩
  rintro ⟨t,m,k⟩
  exact U.belongs.mp (show U.read (op x y) ∈ U.read g from
    U.uniq_ordered k (U.ordered _ _) ▸ m)

end Ultra
end
end BV
