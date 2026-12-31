import TorontoIndependence.Models.ZQuant
import TorontoIndependence.Models.ZTheory

/-!
# Satisfaction for the pure membership language

The syntax and the ordinary realization relation here are Mathlib's.
Free variables, including parameters, have arbitrary index type.
-/
namespace BV
open Name Sets FirstOrder Language
universe u v
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]
variable {α : Type v} {n : ℕ}

def key (t : L.Term α) : α :=
  match t with
  | .var a => a
  | .func f _ => nomatch (show Empty from f)

theorem term_eq {M : Type*} [Membership M M] (t : L.Term α) (v : α → M) :
    t.realize v = v (key t) := by
  cases t with
  | var => rfl
  | func f _ => exact (show Empty from f).elim

def valRel {l : ℕ} (s : Symbol l) (v : Fin l → Name B) : B :=
  match s with
  | .belongs => mem (v 0) (v 1)

def value (v : α → Name B) : ∀ {n : ℕ}, L.BoundedFormula α n → (Fin n → Name B) → B
  | _, .falsum, _ => ⊥
  | _, .equal a b, w => equal (Sum.elim v w (key a)) (Sum.elim v w (key b))
  | _, .rel s t, w => valRel s (fun i => Sum.elim v w (key (t i)))
  | _, .imp φ ψ, w => value v φ w ⇨ value v ψ w
  | _, .all φ, w => ⨅ x, value v φ (Fin.snoc w x)

theorem respects_value (φ : L.BoundedFormula α n) (v : Name B → α → Name B)
    (w : Name B → Fin n → Name B) (hv : ∀ i, Respects (fun x => v x i))
    (hw : ∀ i, Respects (fun x => w x i)) :
    Cong (fun x => value (v x) φ (w x)) := by
  induction φ with
  | falsum => exact Cong.const _
  | equal a b =>
    have t : ∀ i, Respects (fun x => Sum.elim (v x) (w x) i) := by
      rintro (s|t)
      · exact hv s
      · exact hw t
    exact Cong.equal (t (key a)) (t (key b))
  | rel s t =>
    have k : ∀ i, Respects (fun x => Sum.elim (v x) (w x) i) := by
      rintro (a|b)
      · exact hv a
      · exact hw b
    change Symbol _ at s
    cases s
    exact Cong.mem (k (key (t 0))) (k (key (t 1)))
  | imp _ _ i j => exact Cong.imp (i w hw) (j w hw)
  | all _ i =>
    apply Cong.iInf
    intro a
    apply i
    intro j
    cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact .const a
    | cast k => simp only [Fin.snoc_castSucc]; exact hw k

theorem quantifier_cong {n : ℕ} (φ : L.BoundedFormula α (n+1))
    (v : α → Name B) (w : Fin n → Name B) :
    Cong (fun x => value v φ (Fin.snoc w x)) := by
  apply respects_value φ (fun _ => v) (fun x => Fin.snoc w x) (fun i => .const (v i))
  intro j
  cases j using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact .id
  | cast i => simp only [Fin.snoc_castSucc]; exact .const (w i)

namespace Ultra
variable (U : Ultra B)

theorem satisfies (φ : L.BoundedFormula α n) (v : α → Name B) (w : Fin n → Name B) :
    U.yes (value v φ w) ↔ φ.Realize (U.read ∘ v) (U.read ∘ w) := by
  have terms {m : ℕ} (t : L.Term (α ⊕ Fin m)) (w : Fin m → Name B) :
      t.realize (Sum.elim (U.read ∘ v) (U.read ∘ w)) = U.read (Sum.elim v w (key t)) := by
    rw [term_eq]
    cases key t <;> rfl
  induction φ with
  | falsum => exact iff_false_intro U.bot
  | equal a b =>
    rw [BoundedFormula.Realize,terms a,terms b]
    exact U.eq.symm
  | rel s t =>
    rw [BoundedFormula.Realize]
    simp_rw [terms]
    change Symbol _ at s
    cases s
    exact U.belongs.symm
  | imp _ _ i j =>
    rw [value,U.imp,BoundedFormula.Realize]
    exact imp_congr (i w) (j w)
  | all φ i =>
    rw [value,U.all (quantifier_cong φ v w),BoundedFormula.Realize,U.all_read]
    apply forall_congr'
    intro a
    have h := i (Fin.snoc w a)
    rw [Fin.comp_snoc] at h
    exact h

end Ultra
end
end BV
