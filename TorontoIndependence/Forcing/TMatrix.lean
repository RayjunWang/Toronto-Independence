import TorontoIndependence.Forcing.TEvents

/-!
# A Boolean form of the counterexample without poset terminology

The column set J and the countable ordinals index a Boolean matrix.
Every subset is represented by an arbitrary Boolean-valued predicate.
For each predicate we give the Boolean graph of a partial injection.
Where the predicate is unbounded the domain is the whole space and
the range is exactly the predicate. Individual test columns pull
back to columns in both directions.

The comparison clause refers to arbitrary predicates coding possible
values of a sequence of tuple-and-test pairs. The left side says there
is at least one possible value at each index.
-/
open Set Function TorontoRanks TorontoInitial
namespace TT
universe u v
variable {J : Type v} {B : Type u} [CompleteBooleanAlgebra B]

def high (Y : Rk → B) := ⨅ b : Rk, ⨆ a : Ioi b, Y a.val

structure BooleanCopy (M : Rk → J → B) (Y : Rk → B) (H : Rk → Rk → B) : Prop where
  unique : ∀ a b c d, ¬ (a = c ↔ b = d) → H a b ⊓ H c d = ⊥
  total : ∀ a, high Y ≤ ⨆ b, H a b
  onto : ∀ b, high Y ⊓ Y b = high Y ⊓ (⨆ a, H a b)
  forward : ∀ i, ∃ j, ∀ a b, H a b ≤ coin (M b i) (M a j)
  backward : ∀ i, ∃ j, ∀ a b, H a b ≤ coin (M a i) (M b j)

abbrev Mark (J : Type v) (n : ℕ) := (Fin n → Rk) × Finset J

def coincides (M : Rk → J → B) {n : ℕ} (y z : Mark J n) :=
  ⨅ j, ⨅ i : z.2, coin (M (y.1 j) i.val) (M (z.1 j) i.val)

def BooleanCompares (M : Rk → J → B) :=
  ∀ n : ℕ, ∀ W : Rk → Mark J n → B, (⨅ a, ⨆ y, W a y) ≤
    ⨆ a, ⨆ c : Ioi a, ⨆ y, ⨆ z, W a y ⊓ W c.val z ⊓ coincides M y z

structure BooleanPattern (M : Rk → J → B) : Prop where
  separates : ∀ a b, a ≠ b → (⊤ : B) ≤ ⨆ i, (coin (M a i) (M b i))ᶜ
  accumulates : ∀ F : Set J, F.Finite → (⊤ : B) ≤
    ⨆ a : Iio firstLimit, ⨅ i : F, coin (M a.val i.val) (M firstLimit i.val)
  copies : ∀ Y : Rk → B, ∃ H, BooleanCopy M Y H
  compares : BooleanCompares M

/-- A countable sequence of possible values without overlap within
a row has a common countable ordinal bound. -/
def PreservesFirstUncountable (B : Type u) [CompleteBooleanAlgebra B] :=
  ∀ H : ℕ → Rk → B, (∀ n a b, a ≠ b → H n a ⊓ H n b = ⊥) →
    ∃ c : Rk, ∀ n, ∀ a ≥ c, H n a = ⊥



variable {I : Type 1} {e : Q I → B}

theorem Completion.support (h : Completion e) {A : Type v} (f : A → B)
    (sep : ∀ a b, a ≠ b → f a ⊓ f b = ⊥) : {a | f a ≠ ⊥}.Countable := by
  let S := {a | f a ≠ ⊥}
  choose p hp using fun a : S => h.dense _ a.property
  have inj : ∀ i j, Q.Cmp (p i) (p j) → i = j := by
    intro i j m
    obtain ⟨q,iq,jq,_⟩ := m.merge
    have le : e q ≤ f i.val ⊓ f j.val :=
      le_inf ((h.stronger iq).trans (hp i)) ((h.stronger jq).trans (hp j))
    by_contra ne
    exact h.positive q (le_bot_iff.mp (le.trans_eq (sep _ _ (fun k => ne (Subtype.ext k)))))
  have ct : (range p).Countable := by
    apply Q.ccc
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ m
    exact congrArg p (inj i j m)
  have := ct.to_subtype
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := fun i : S => (⟨p i,mem_range_self i⟩ : range p))
  intro i j k
  exact inj i j (Q.common (congrArg Subtype.val k).le le_rfl)

theorem Completion.preserves (h : Completion e) : PreservesFirstUncountable B := by
  intro H dis
  have ct : (⋃ n, {a | H n a ≠ ⊥}).Countable :=
    countable_iUnion (fun n => h.support _ (dis n))
  obtain ⟨c,hc⟩ := bound ct id
  refine ⟨c,?_⟩
  intro n a le
  by_contra bad
  exact (hc a (mem_iUnion.mpr ⟨n,bad⟩)).not_ge le

end TT
