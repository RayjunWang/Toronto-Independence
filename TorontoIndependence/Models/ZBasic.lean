import TorontoIndependence.Models.ZSchemas

/-!
# Elementary set operations

Membership in a union and inclusion in a power set are calculated in
the algebra. The last part interprets these identities in the quotient.
-/
namespace BV
open Sets
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

namespace Name
variable {x y z t : Name B} {p b : B}

def empty : Name B := mk PEmpty (fun i => nomatch i) (fun i => nomatch i)

@[simp] theorem mem_empty (x : Name B) : mem x empty = ⊥ := by
  apply le_bot_iff.mp
  apply memE le_rfl
  intro i
  exact (show PEmpty from i).elim

def pair (x y : Name B) : Name B :=
  mk (ULift.{u} Bool) (fun _ => ⊤) (fun i => if i.down then y else x)

theorem mem_pair (t x y : Name B) :
    mem t (pair x y) = equal t x ⊔ equal t y := by
  apply le_antisymm
  · apply memE le_rfl
    rintro ⟨b⟩ q _ _ h
    cases b
    · exact h.trans le_sup_left
    · exact h.trans le_sup_right
  · apply sup_le
    · exact memI (y := pair x y) (ULift.up false) le_top le_rfl
    · exact memI (y := pair x y) (ULift.up true) le_top le_rfl

def union (x : Name B) : Name B :=
  mk (Σ i : x.idx, (x.sub i).idx) (fun t => x.wt t.1 ⊓ (x.sub t.1).wt t.2)
    (fun t => (x.sub t.1).sub t.2)

theorem mem_union (z x : Name B) : mem z (union x) = bex x (fun y => mem z y) := by
  apply le_antisymm
  · apply memE le_rfl
    rintro ⟨i,j⟩ p _ m e
    change p ≤ x.wt i ⊓ (x.sub i).wt j at m
    apply bexI (x.sub i) ((m.trans inf_le_left).trans (child _ i))
    exact memI j (m.trans inf_le_right) e
  · apply bexChildren (Cong.mem (.const z) .id) le_rfl
    intro i q _ qi h
    apply memE h
    intro j r l rj e
    exact memI (y := union x) (⟨i,j⟩ : Σ a, (x.sub a).idx)
      (le_inf (l.trans qi) rj) e

def restrict (x : Name B) (f : x.idx → B) : Name B :=
  mk x.idx (fun i => x.wt i ⊓ f i) x.sub

theorem sub_restrict (x : Name B) (f : x.idx → B) (p : B) :
    p ≤ linked (restrict x f) x := by
  apply ballI
  intro z q _ a
  apply memE a
  intro i r _ k e
  exact memI (y := x) i (k.trans inf_le_left) e

theorem restricted (h : p ≤ linked y x) :
    p ≤ equal y (restrict x (fun i => mem (x.sub i) y)) := by
  apply ext
  · intro t q l a
    apply memE (linkedE (l.trans h) a)
    intro i r m w e
    exact memI (y := restrict x _) i (le_inf w (move e (m.trans a))) e
  · intro t q _ a
    apply memE a
    intro i r _ w e
    exact move (sym e) (w.trans inf_le_right)

def power (x : Name B) : Name B :=
  mk (x.idx → B) (fun _ => ⊤) (restrict x)

theorem mem_power (y x : Name B) : mem y (power x) = linked y x := by
  apply le_antisymm
  · apply memE le_rfl
    intro f p _ _ e
    exact Cong.linked .id (.const x) (sym e) (sub_restrict x f p)
  · exact memI (y := power x) (fun i => mem (x.sub i) y) le_top (restricted le_rfl)

def sep (x : Name B) (f : Name B → B) := restrict x (fun i => f (x.sub i))

theorem mem_sep {f : Name B → B} (h : Cong f) (t x : Name B) :
    mem t (sep x f) = mem t x ⊓ f t := by
  apply le_antisymm
  · apply memE le_rfl
    intro i p _ w e
    exact le_inf (memI (y := x) i (w.trans inf_le_left) e) (h (sym e) (w.trans inf_le_right))
  · apply memE inf_le_left
    intro i p l w e
    exact memI (y := sep x f) i (le_inf w (h e (l.trans inf_le_right))) e

end Name

open Name
namespace Ultra
variable (U : Ultra B)

theorem empty_world : IsEmpty (U.read empty) := by
  intro x
  obtain ⟨t,rfl⟩ := U.rep x
  rw [U.belongs,mem_empty]
  exact U.bot

theorem pair_world (x y : Name B) : Pair (U.read (pair x y)) (U.read x) (U.read y) := by
  intro z
  obtain ⟨t,rfl⟩ := U.rep z
  rw [U.belongs,mem_pair,U.sup,U.eq,U.eq]

theorem pair_exists (x y : U.World) : ∃ t, Pair t x y := by
  obtain ⟨a,rfl⟩ := U.rep x
  obtain ⟨b,rfl⟩ := U.rep y
  exact ⟨_,U.pair_world a b⟩

theorem union_exists (x : U.World) :
    ∃ t : U.World, ∀ z, z ∈ t ↔ ∃ y, y ∈ x ∧ z ∈ y := by
  obtain ⟨a,rfl⟩ := U.rep x
  refine ⟨U.read (Name.union a),?_⟩
  intro z
  obtain ⟨t,rfl⟩ := U.rep z
  rw [U.belongs,mem_union,U.bex_iff (Cong.mem (.const _) .id),U.ex_read]
  rfl

theorem power_exists (x : U.World) :
    ∃ t : U.World, ∀ z, z ∈ t ↔ IsSub z x := by
  obtain ⟨a,rfl⟩ := U.rep x
  refine ⟨U.read (power a),?_⟩
  intro z
  obtain ⟨t,rfl⟩ := U.rep z
  rw [U.belongs,mem_power,U.linked_iff]
  rfl

theorem separate {P : U.World → Prop} {f : Name B → B} (h : U.represents P f)
    (A : U.World) : ∃ S : U.World, ∀ x, x ∈ S ↔ x ∈ A ∧ P x := by
  obtain ⟨a,rfl⟩ := U.rep A
  refine ⟨U.read (sep a f),?_⟩
  intro x
  obtain ⟨t,rfl⟩ := U.rep x
  rw [U.belongs,mem_sep h.1,U.inf,h.2,U.belongs]

end Ultra
end
end BV
