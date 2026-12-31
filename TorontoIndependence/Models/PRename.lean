import TorontoIndependence.Models.PIndependence

/-!
# A second, independently specified first-order theory of ZFC

Transfer the models to the membership language and the ZFC theory
defined in the constructible-universe dependency. The parameter lists
in the two libraries differ. Here we rename in the other direction.
-/
namespace Crosscheck
open FirstOrder Language Sets
noncomputable section

def back : Language.setTheory →ᴸ Sets.L where
  onFunction := fun {_} f => nomatch (show Empty from f)
  onRelation := fun {n} f =>
    match (show setTheoryRel n from f) with
    | .mem => Sets.Symbol.belongs

variable {M : Type*} [Membership M M]
local instance meaning : Language.setTheory.Structure M := setTheoryStructure (· ∈ ·)

local instance backward : back.IsExpansionOn M where
  map_onFunction := fun {_} f => nomatch (show Empty from f)
  map_onRelation := by
    intro n R x
    change setTheoryRel n at R
    cases R
    rfl

theorem forward : Inner.bridge.IsExpansionOn M where
  map_onFunction := fun {_} f => nomatch (show Empty from f)
  map_onRelation := by
    intro n R x
    change Sets.Symbol n at R
    cases R
    rfl

variable {n : ℕ}

def pack (v : Fin n → M) (a : M) (i : ℕ) := if h : i < n then v ⟨i,h⟩ else a

def one (n : ℕ) : Fin (n+1) → Option ℕ := Fin.snoc (fun i : Fin n => some i.val) none

def two (n : ℕ) : Fin (n+2) → Option (Option ℕ) :=
  Fin.snoc (fun i => (one n i).map some) (some none)

omit [Membership M M] in
theorem pack_cast (v : Fin n → M) (a : M) (i : Fin n) : pack v a i = v i := by
  simp [pack]

omit [Membership M M] in
theorem one_env (v : Fin n → M) (a x : M) :
    (fun s => Option.elim s x (pack v a)) ∘ one n = Fin.snoc v x := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [one]
  | cast j => simp [one,pack_cast]

omit [Membership M M] in
theorem two_env (v : Fin n → M) (a x y : M) :
    (fun s => Option.elim s x (fun t => Option.elim t y (pack v a))) ∘ two n =
      Fin.snoc (Fin.snoc v x) y := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [two]
  | cast j =>
    cases j using Fin.lastCases with
    | last => simp [two,one]
    | cast k => simp [two,one,pack_cast]

theorem sep (φ : Language.setTheory.Formula (Fin (n+1))) (v : Fin n → M) (a x : M) :
    unary (back.onFormula (Formula.relabel (one n) φ)) (pack v a) x ↔
      φ.Realize (Fin.snoc v x) := by
  rw [unary,back.realize_onFormula,Formula.realize_relabel,one_env]

theorem repl (φ : Language.setTheory.Formula (Fin (n+2))) (v : Fin n → M) (a x y : M) :
    binary (back.onFormula (Formula.relabel (two n) φ)) (pack v a) x y ↔
      φ.Realize (Fin.snoc (Fin.snoc v x) y) := by
  rw [binary,back.realize_onFormula,Formula.realize_relabel,two_env]

theorem zf (h : Sets.ZFC M) : M ⊨ Theory.ZF := by
  apply Theory.model_ZF_iff.mpr
  intro ax
  cases ax with
  | extensionality => exact fun _ _ => h.ext
  | emptySet => exact h.empty
  | pairing => exact h.pair
  | union => exact h.union
  | powerSet => exact h.power
  | infinity => exact h.infinity
  | foundation => exact h.regularity
  | separation n φ =>
    intro v a
    obtain ⟨s,k⟩ := h.separation (back.onFormula (Formula.relabel (one n) φ)) (pack v a) a
    exact ⟨s,fun x => (k x).trans (and_congr_right' (sep φ v a x))⟩
  | replacement n φ =>
    intro v a f
    have unique : ∀ x, x ∈ a → ∃! y,
        binary (back.onFormula (Formula.relabel (two n) φ)) (pack v a) x y := by
      intro x m
      obtain ⟨y,k,j⟩ := f x m
      exact ⟨y,(repl _ _ _ _ _).mpr k,fun z b => j z ((repl _ _ _ _ _).mp b)⟩
    obtain ⟨s,k⟩ := h.replacement _ _ _ unique
    exact ⟨s,fun y => (k y).trans (exists_congr fun x => and_congr_right' (repl φ v a x y))⟩

end
end Crosscheck
