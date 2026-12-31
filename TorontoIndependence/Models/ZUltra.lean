import TorontoIndependence.Models.ZMix
import Mathlib.Order.PrimeIdeal

/-!
# The ordinary quotient

The only ultrafilter laws used are properness and the finite Boolean
operations. The maximum principle gives the quantifier laws without
any completeness requirement on this ultrafilter.
-/
namespace BV
open Name
universe u
noncomputable section

structure Ultra (B : Type u) [CompleteBooleanAlgebra B] where
  yes : B → Prop
  top : yes ⊤
  bot : ¬ yes ⊥
  up : ∀ ⦃a b⦄, a ≤ b → yes a → yes b
  meet : ∀ ⦃a b⦄, yes a → yes b → yes (a ⊓ b)
  decide : ∀ a, yes a ∨ yes (aᶜ)

namespace Ultra
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem exists_ultra (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B] :
    Nonempty (Ultra B) := by
  obtain ⟨I,hI⟩ := Order.Ideal.exists_maximal (P := B)
  have pr : I.IsPrime := hI.isPrime
  refine ⟨⟨fun a => a ∉ I,hI.top_notMem,fun h => h I.bot_mem,?_,?_,?_⟩⟩
  · intro a b l n t
    exact n (I.lower l t)
  · intro a b ha hb h
    exact (pr.mem_or_mem h).elim ha hb
  · intro a
    by_cases ha : a ∈ I
    · right
      exact fun k => hI.notMem_of_compl_mem k ha
    · exact Or.inl ha

variable (U : Ultra B) {a b c : B}

theorem of_top (h : ⊤ ≤ a) : U.yes a := U.up h U.top

theorem rule (ha : U.yes a) (hb : U.yes b)
    (k : ∀ p, p ≤ a → p ≤ b → p ≤ c) : U.yes c :=
  U.up (k _ inf_le_left inf_le_right) (U.meet ha hb)

@[simp] theorem inf : U.yes (a ⊓ b) ↔ U.yes a ∧ U.yes b :=
  ⟨fun h => ⟨U.up inf_le_left h,U.up inf_le_right h⟩,fun h => U.meet h.1 h.2⟩

@[simp] theorem neg : U.yes aᶜ ↔ ¬ U.yes a :=
  ⟨fun h k => U.bot (U.up inf_compl_eq_bot.le (U.meet k h)),
    fun n => (U.decide a).resolve_left n⟩

@[simp] theorem sup : U.yes (a ⊔ b) ↔ U.yes a ∨ U.yes b := by
  constructor
  · intro h
    by_contra no
    rw [not_or] at no
    have t := U.meet (U.neg.mpr no.1) (U.neg.mpr no.2)
    rw [← compl_sup] at t
    exact U.neg.mp t h
  · exact fun h => h.elim (U.up le_sup_left) (U.up le_sup_right)

@[simp] theorem imp : U.yes (a ⇨ b) ↔ (U.yes a → U.yes b) := by
  rw [himp_eq,U.sup,U.neg,or_comm]
  exact imp_iff_not_or.symm

theorem ex {f : Name B → B} (h : Cong f) :
    U.yes (⨆ x, f x) ↔ ∃ x, U.yes (f x) := by
  obtain ⟨y,hy⟩ := maximum h
  exact ⟨fun l => ⟨y,U.up hy l⟩, fun ⟨x,hx⟩ => U.up (le_iSup _ x) hx⟩

theorem all {f : Name B → B} (h : Cong f) :
    U.yes (⨅ x, f x) ↔ ∀ x, U.yes (f x) := by
  obtain ⟨y,hy⟩ := minimum h
  exact ⟨fun l x => U.up (iInf_le _ x) l,fun k => U.up hy (k y)⟩

def equiv : Setoid (Name B) where
  r x y := U.yes (equal x y)
  iseqv := {
    refl := fun x => U.of_top (eqR x _)
    symm := fun h => U.up (sym le_rfl) h
    trans := fun h k => U.rule h k (fun _ => chain)
  }

def World := Quotient U.equiv

def read (x : Name B) : U.World := Quotient.mk U.equiv x

theorem rep (x : U.World) : ∃ y, U.read y = x := Quotient.exists_rep x

theorem eq {x y : Name B} : U.read x = U.read y ↔ U.yes (equal x y) :=
  Quotient.eq

instance instMem : Membership U.World U.World where
  mem := Quotient.lift₂ (fun y x => U.yes (mem x y)) (by
    intro a b c d h k
    change U.yes (equal a c) at h
    change U.yes (equal b d) at k
    apply propext
    exact ⟨fun t => U.rule (U.meet h k) t fun _ e m =>
      transport (e.trans inf_le_left) (move (e.trans inf_le_right) m),
      fun t => U.rule (U.meet h k) t fun _ e m =>
      transport (sym (e.trans inf_le_left)) (move (sym (e.trans inf_le_right)) m)⟩)

theorem belongs {x y : Name B} : U.read x ∈ U.read y ↔ U.yes (mem x y) := Iff.rfl

theorem ex_read {P : U.World → Prop} : (∃ x, P x) ↔ ∃ y, P (U.read y) := by
  refine ⟨?_,fun ⟨y,h⟩ => ⟨_,h⟩⟩
  rintro ⟨x,h⟩
  obtain ⟨y,rfl⟩ := U.rep x
  exact ⟨y,h⟩

theorem all_read {P : U.World → Prop} : (∀ x, P x) ↔ ∀ y, P (U.read y) := by
  refine ⟨fun h y => h _,?_⟩
  intro h x
  obtain ⟨y,rfl⟩ := U.rep x
  exact h y

end Ultra
end
end BV
