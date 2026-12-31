import TorontoIndependence.Forcing.TCopyLift
import Mathlib.Data.Finite.Sum

/-!
# Marked rows for the bit factor

Only assignments to points active at this step can be queried by a
color. Mark their arguments, including the actual label. Conditions
retain all other assignments as well.
-/

open Set Function TorontoRanks TT.Q TT.Pt TorontoThinning
open TorontoCopy (Good)
namespace TT.Paint

variable {I : Type 1} {J : Type} {S : Set I} {i : I}

def live (S : Set I) (i : I) (p : Q I) := {a ∈ colors i p | On S a.1}

structure Marks (S : Set I) (i : I) (p : Rk → Q I) (y : Rk → Tuple I J) : Prop where
  compat : ∀ a b, a < b → Good (colors i (p b) ∪ colors i (p a))
  small : ∀ a j, On S (y a j)
  pattern : ∀ j, (∀ a b, y a j = y b j) ∨ Injective (fun a => y a j)
  labels : ∀ a b j k, (y a j).lab i = (y a k).lab i → (y b j).lab i = (y b k).lab i
  mark : ∀ a b x n v, (x,n,v) ∈ colors i (p a) → On S x →
    ∃ j, y a j = x ∧ (y b j,n,v) ∈ colors i (p b)

theorem marked [Finite J] (i : I) (p : Rk → Q I) (x : Rk → Tuple I J)
    (sx : ∀ a j, On S (x a j)) :
    ∃ f : Rk → Rk, StrictMono f ∧ ∃ n : ℕ, ∃ y : Rk → Tuple I (J ⊕ Fin n),
      (∀ a j, y a (.inl j) = x (f a) j) ∧ Marks S i (p ∘ f) y := by
  obtain ⟨f,up,compat⟩ := bits (fun a => colors i (p a)) (fun _ => good _ _)
  obtain ⟨g,hg,n,M,en⟩ := enumerate (fun a => live S i (p (f a)))
    (fun a => (good i _).fin.sep _)
  let z := fun a => Sum.elim (x (f (g a))) fun j => (M a j).1
  let color := fun a => (fun j => (M a j).2, fun j k => (z a j).lab i = (z a k).lab i)
  obtain ⟨k,hk,co⟩ := homogeneous color
  obtain ⟨l,hl,R,rows⟩ := thin (fun a => z (k a)) (fun u => {u}) countable_singleton
  let r := k ∘ l
  let d := (f ∘ g) ∘ r
  have mono : StrictMono r := hk.comp hl
  have same : ∀ a b, color (r a) = color (r b) := fun a b => co (l a) (l b)
  refine ⟨d,(up.comp hg).comp mono,n,z ∘ r,fun _ _ => rfl,?_⟩
  refine ⟨fun _ _ lt => compat _ _ (hg (mono lt)),?_,rows.pattern,?_,?_⟩
  · rintro a (j|j)
    · exact sx _ _
    · have e : M (r a) j ∈ live S i (p (d a)) :=
        ((Set.range_eq_iff _ _).mp (en (r a))).1 j
      exact e.2
  · intro a b j u e
    exact Eq.mp (congrFun (congrFun (Prod.mk.inj (same a b)).2 j) u) e
  · intro a b v t w he hv
    obtain ⟨j,ej⟩ := ((Set.range_eq_iff _ _).mp (en (r a))).2 (v,t,w) ⟨he,hv⟩
    have eb : M (r b) j ∈ live S i (p (d b)) := ((Set.range_eq_iff _ _).mp (en (r b))).1 j
    have e : (M (r b) j).2 = (t,w) :=
      (congrFun (Prod.mk.inj (same b a)).1 j).trans (Prod.mk.inj ej).2
    refine ⟨.inr j,congrArg Prod.fst ej,?_⟩
    rw [← show (M (r b) j).2.1 = t from (Prod.mk.inj e).1,
        ← show (M (r b) j).2.2 = w from (Prod.mk.inj e).2]
    exact eb.1

theorem skip [Finite J] {p : Rk → Q I} {y : Rk → Tuple I J} (ma : Marks S i p y)
    (b : Rk) {Z : Set (Pt I)} (fz : Z.Finite) :
    ∃ R : Set Rk, R.Finite ∧ ∀ a ∉ R, ∀ j, y a j ∈ Z → y a j = y b j := by
  let f := fun j => {a | y a j ∈ Z ∧ y a j ≠ y b j}
  have fin : ∀ j, (f j).Finite := by
    intro j
    rcases ma.pattern j with eq|inj
    · exact finite_empty.subset fun a h => (h.2 (eq a b)).elim
    · exact (fz.preimage inj.injOn).subset fun a h => h.1
  exact ⟨⋃ j, f j,finite_iUnion fin,fun a ha j e =>
    by_contra fun ne => ha (mem_iUnion.mpr ⟨j,e,ne⟩)⟩

end TT.Paint
