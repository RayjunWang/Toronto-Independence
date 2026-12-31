import Mathlib.ModelTheory.Satisfiability
import ConstructibleUniverse.ModelTheory.SetTheory.ZFC

set_option autoImplicit false

namespace TorontoIndependence
open FirstOrder Language
open scoped FirstOrder

noncomputable section
namespace Code

abbrev L := Language.setTheory
variable {α : Type}

def belongs (x y : α) : L.Formula α :=
  .rel memRel ![.var (.inl x),.var (.inl y)]

def same (x y : α) : L.Formula α := (Term.var x).equal (Term.var y)

def up (x : Option α) : α ⊕ Unit := Option.elim x (.inr ()) Sum.inl

def uni (f : (α → Option α) → Option α → L.Formula (Option α)) : L.Formula α :=
  Formula.iAlls Unit (Formula.relabel up (f some none))

def ex (f : (α → Option α) → Option α → L.Formula (Option α)) : L.Formula α :=
  (uni (fun l x => (f l x).not)).not

def two (f : (α → Option (Option α)) → Option (Option α) → Option (Option α) →
    L.Formula (Option (Option α))) : L.Formula α :=
  uni fun l x => uni fun r y => f (r ∘ l) (r x) y

def both (f : (α → Option (Option α)) → Option (Option α) → Option (Option α) →
    L.Formula (Option (Option α))) : L.Formula α :=
  ex fun l x => ex fun r y => f (r ∘ l) (r x) y

abbrev O3 (α : Type) := Option (Option (Option α))

def three (f : (α → O3 α) → O3 α → O3 α → O3 α → L.Formula (O3 α)) : L.Formula α :=
  two fun l x y => uni fun r z => f (r ∘ l) (r x) (r y) z

def sub (a b : α) : L.Formula α :=
  uni fun l x => belongs x (l a) ⟹ belongs x (l b)

def empty (a : α) : L.Formula α :=
  uni fun l x => (belongs x (l a)).not

def pair (t a b : α) : L.Formula α :=
  uni fun l x => belongs x (l t) ⇔ same x (l a) ⊔ same x (l b)

def ordered (t a b : α) : L.Formula α :=
  both fun l x y => pair x (l a) (l a) ⊓ (pair y (l a) (l b) ⊓ pair (l t) x y)

def edge (g a b : α) : L.Formula α :=
  ex fun l t => belongs t (l g) ⊓ ordered t (l a) (l b)

def isUnion (w a : α) : L.Formula α :=
  uni fun l x => belongs x (l w) ⇔
    ex (fun r y => belongs y (r (l a)) ⊓ belongs (r x) y)

def isInter (w a b : α) : L.Formula α :=
  uni fun l x => belongs x (l w) ⇔ belongs x (l a) ⊓ belongs x (l b)

def topology (X T : α) : L.Formula α :=
  (uni fun l u => belongs u (l T) ⟹ sub u (l X)) ⊓
  ((ex fun l u => belongs u (l T) ⊓ empty u) ⊓
  (belongs X T ⊓
  ((two fun l u v => belongs u (l T) ⟹ belongs v (l T) ⟹
      ex (fun r w => belongs w (r (l T)) ⊓ isInter w (r u) (r v))) ⊓
   (uni fun l A => sub A (l T) ⟹
      ex (fun r w => belongs w (r (l T)) ⊓ isUnion w (r A))))))

def hausdorff (X T : α) : L.Formula α :=
  two fun l x y =>
    belongs x (l X) ⟹ belongs y (l X) ⟹ (same x y).not ⟹
      both (fun r u v => belongs u (r (l T)) ⊓ (belongs v (r (l T)) ⊓
        (belongs (r x) u ⊓ (belongs (r y) v ⊓
          (uni fun s z => belongs z (s u) ⟹ (belongs z (s v)).not)))))

def discrete (X T : α) : L.Formula α :=
  uni fun l u => sub u (l X) ⟹ belongs u (l T)

def bijection (X Y g : α) : L.Formula α :=
  (uni fun l t => belongs t (l g) ⟹ both (fun r x y =>
    belongs x (r (l X)) ⊓ (belongs y (r (l Y)) ⊓ ordered (r t) x y))) ⊓
  ((uni fun l x => belongs x (l X) ⟹
    ex (fun r y => belongs y (r (l Y)) ⊓ edge (r (l g)) (r x) y)) ⊓
  ((uni fun l y => belongs y (l Y) ⟹
    ex (fun r x => belongs x (r (l X)) ⊓ edge (r (l g)) x (r y))) ⊓
  ((three fun l x y z => edge (l g) x y ⟹ edge (l g) x z ⟹ same y z) ⊓
   (three fun l x y z => edge (l g) x z ⟹ edge (l g) y z ⟹ same x y))))

def corresponding (X Y g u v : α) : L.Formula α :=
  two fun l x y => belongs x (l X) ⟹ belongs y (l Y) ⟹ edge (l g) x y ⟹
    (belongs x (l u) ⇔ belongs y (l v))

def homeomorphism (X Y T g : α) : L.Formula α :=
  bijection X Y g ⊓
  ((uni fun l v => belongs v (l T) ⟹ ex (fun r u =>
    belongs u (r (l T)) ⊓ corresponding (r (l X)) (r (l Y)) (r (l g)) u (r v))) ⊓
   (uni fun l u => belongs u (l T) ⟹ ex (fun r v =>
    belongs v (r (l T)) ⊓ corresponding (r (l X)) (r (l Y)) (r (l g)) (r u) v)))

def toronto (X T : α) : L.Formula α :=
  uni fun l Y => sub Y (l X) ⟹
    (ex fun r g => bijection (r (l X)) (r Y) g) ⟹
    (ex fun r g => homeomorphism (r (l X)) (r Y) (r (l T)) g)

end Code

open Code in
def existence : Language.setTheory.Sentence :=
  both fun _ X T =>
    topology X T ⊓ (hausdorff X T ⊓ (toronto X T ⊓ (discrete X T).not))

end
end TorontoIndependence
