import TorontoIndependence.Models.ZUltra

/-!
# Bounded and unbounded Boolean quantifiers

Congruence turns a universal statement about a set into one obligation
per child. Interpretation in the quotient still quantifies over every
element, including mixed names.
-/
namespace BV
universe u v
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]
namespace Name
variable {x y z t : Name B} {p a b : B} {f g : Name B → B}

def Respects (f : Name B → Name B) :=
  ∀ ⦃x y : Name B⦄ ⦃p : B⦄, p ≤ equal x y → p ≤ equal (f x) (f y)

theorem Respects.id : Respects (fun x : Name B => x) := fun {_ _ _} e => e
theorem Respects.const (x : Name B) : Respects (fun _ => x) := fun {_ _ _} _ => eqR _ _

theorem Cong.const (a : B) : Cong (fun _ => a) := fun {_ _ _} _ h => h

theorem Cong.equal {f g : Name B → Name B} (F : Respects f) (G : Respects g) :
    Cong (fun x => Name.equal (f x) (g x)) :=
  fun {_ _ _} e h => chain (sym (F e)) (chain h (G e))

theorem Cong.mem {f g : Name B → Name B} (F : Respects f) (G : Respects g) :
    Cong (fun x => Name.mem (f x) (g x)) :=
  fun {_ _ _} e h => transport (G e) (move (F e) h)

theorem Cong.inf (F : Cong f) (G : Cong g) : Cong (fun x => f x ⊓ g x) :=
  fun {_ _ _} e h => le_inf (F e (h.trans inf_le_left)) (G e (h.trans inf_le_right))

theorem Cong.sup (F : Cong f) (G : Cong g) : Cong (fun x => f x ⊔ g x) := by
  intro x y p e h
  exact casesOr h (fun _ l k => (F (l.trans e) k).trans le_sup_left)
    (fun _ l k => (G (l.trans e) k).trans le_sup_right)

theorem Cong.imp (F : Cong f) (G : Cong g) : Cong (fun x => f x ⇨ g x) := by
  intro x y p e h
  exact impI fun _ l k => G (l.trans e) (mp (l.trans h) (F (sym (l.trans e)) k))

theorem Cong.iInf {I : Sort v} {f : Name B → I → B}
    (F : ∀ i, Cong fun x => f x i) : Cong (fun x => ⨅ i, f x i) :=
  fun {_ _ _} e h => le_iInf fun i => F i e (h.trans (iInf_le _ i))

theorem Cong.iSup {I : Sort v} {f : Name B → I → B}
    (F : ∀ i, Cong fun x => f x i) : Cong (fun x => ⨆ i, f x i) := by
  intro x y p e h
  exact casesJoin h (fun i _ l k => le_iSup_of_le i (F i (l.trans e) k))

def ball (x : Name B) (f : Name B → B) := ⨅ z, mem z x ⇨ f z

def bex (x : Name B) (f : Name B → B) := ⨆ z, mem z x ⊓ f z

theorem Cong.ball {s : Name B → Name B} {h : Name B → Name B → B}
    (S : Respects s) (H : ∀ z, Cong fun x => h x z) :
    Cong (fun x => Name.ball (s x) (h x)) :=
  Cong.iInf fun z => ((Cong.mem (.const z) S).imp (H z))

theorem Cong.bex {s : Name B → Name B} {h : Name B → Name B → B}
    (S : Respects s) (H : ∀ z, Cong fun x => h x z) :
    Cong (fun x => Name.bex (s x) (h x)) :=
  Cong.iSup fun z => ((Cong.mem (.const z) S).inf (H z))

theorem ballI (k : ∀ z, ∀ q ≤ p, q ≤ mem z x → q ≤ f z) : p ≤ ball x f :=
  le_iInf fun z => impI (k z)

theorem ballE (h : p ≤ ball x f) (m : p ≤ mem z x) : p ≤ f z :=
  mp (h.trans (iInf_le _ z)) m

theorem bexI (z : Name B) (m : p ≤ mem z x) (h : p ≤ f z) : p ≤ bex x f :=
  le_iSup_of_le z (le_inf m h)

theorem bexE (h : p ≤ bex x f)
    (k : ∀ z, ∀ q ≤ p, q ≤ mem z x → q ≤ f z → q ≤ b) : p ≤ b :=
  casesJoin h fun z q l t => k z q l (t.trans inf_le_left) (t.trans inf_le_right)

theorem ballChildren (F : Cong f)
    (k : ∀ i, ∀ q ≤ p, q ≤ x.wt i → q ≤ f (x.sub i)) : p ≤ ball x f := by
  apply ballI
  intro z q l a
  apply memE a
  intro i r m s e
  exact F (sym e) (k i r (m.trans l) s)

theorem bexChildren (F : Cong f) (h : p ≤ bex x f)
    (k : ∀ i, ∀ q ≤ p, q ≤ x.wt i → q ≤ f (x.sub i) → q ≤ b) : p ≤ b := by
  apply bexE h
  intro z q l a t
  apply memE a
  intro i r m s e
  exact k i r (m.trans l) s (F e (m.trans t))

def linked (x y : Name B) := ball x (fun z => mem z y)

theorem Cong.linked {s t : Name B → Name B} (S : Respects s) (T : Respects t) :
    Cong (fun x => Name.linked (s x) (t x)) :=
  Cong.ball S fun z => Cong.mem (.const z) T

theorem incl (h : p ≤ equal x y) : p ≤ linked x y :=
  ballI fun _ _ l t => transport (l.trans h) t

theorem linkedE (h : p ≤ linked x y) (m : p ≤ mem z x) : p ≤ mem z y :=
  ballE (f := fun t => mem t y) h m

theorem eq_of_linked (h : p ≤ linked x y) (g : p ≤ linked y x) : p ≤ equal x y :=
  ext (fun _ _ l m => linkedE (l.trans h) m) (fun _ _ l m => linkedE (l.trans g) m)

end Name
open Name
namespace Ultra
variable (U : Ultra B) {x y : Name B} {f : Name B → B}

theorem ball_iff (h : Cong f) :
    U.yes (ball x f) ↔ ∀ z, U.read z ∈ U.read x → U.yes (f z) :=
  (U.all ((Cong.mem .id (.const x)).imp h)).trans (forall_congr' fun _ => U.imp)

theorem bex_iff (h : Cong f) :
    U.yes (bex x f) ↔ ∃ z, U.read z ∈ U.read x ∧ U.yes (f z) :=
  (U.ex ((Cong.mem .id (.const x)).inf h)).trans (exists_congr fun _ => U.inf)

theorem linked_iff :
    U.yes (linked x y) ↔ ∀ z : U.World, z ∈ U.read x → z ∈ U.read y :=
  (U.ball_iff (Cong.mem .id (.const y))).trans
    (U.all_read (P := fun z => z ∈ U.read x → z ∈ U.read y)).symm

theorem world_ext {x y : U.World} (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  obtain ⟨a,rfl⟩ := U.rep x
  obtain ⟨b,rfl⟩ := U.rep y
  exact U.eq.mpr (U.rule (U.linked_iff.mpr fun z => (h z).mp)
    (U.linked_iff.mpr fun z => (h z).mpr) fun _ => eq_of_linked)

end Ultra
end
end BV
