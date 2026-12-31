import TorontoIndependence.Models.ZTopology

/-!
# A local continuity test inside the quotient

For an open target v we form the union of all basic sets e whose
points in the domain have images in v. This is an actual internal
set. It works even when the domain is a subspace and the required
open set is to be taken in the ambient space.
-/
namespace BV
open Sets
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

namespace Name

def mapsTo (a c : Name B) (r : Name B → Name B → B) (e v : Name B) :=
  ball a fun x => ball c fun y => r x y ⇨ mem x e ⇨ mem y v

def preOpen (a c d : Name B) (r : Name B → Name B → B) (v z : Name B) :=
  bex d fun e => mem z e ⊓ mapsTo a c r e v

variable {a c d e v : Name B} {r : Name B → Name B → B}

theorem maps_cong {s t : Name B → Name B} (S : Respects s) (T : Respects t) :
    Cong (fun z => mapsTo a c r (s z) (t z)) :=
  Cong.ball (.const a) fun x => Cong.ball (.const c) fun y =>
    (Cong.const (r x y)).imp ((Cong.mem (.const x) S).imp (Cong.mem (.const y) T))

theorem pre_cong : Cong (preOpen a c d r v) :=
  Cong.bex (.const d) fun e => (Cong.mem .id (.const e)).inf (.const _)

def localTest (a c d : Name B) (r : Name B → Name B → B) (x y : Name B) :=
  r x y ⇨ ball d fun v => mem y v ⇨ preOpen a c d r v x

theorem lt_left (h : Cong₂ r) (y : Name B) :
    Cong (fun x => localTest a c d r x y) :=
  (h.fst y).imp (Cong.ball (.const d) fun v => (Cong.const (mem y v)).imp pre_cong)

theorem lt_right (h : Cong₂ r) (x : Name B) :
    Cong (localTest a c d r x) :=
  (h.snd x).imp (Cong.ball (.const d) fun v => (Cong.mem .id (.const v)).imp (.const _))

end Name
open Name
namespace Ultra
variable (U : Ultra B) {a c d e v z : Name B}
variable {r : Name B → Name B → B} {R : U.World → U.World → Prop}

theorem maps_iff (h : U.represents₂ R r) :
    U.yes (mapsTo a c r e v) ↔
    ∀ x y, x ∈ U.read a → y ∈ U.read c → R x y → x ∈ U.read e → y ∈ U.read v := by
  have k : Cong (fun x => ball c fun y => r x y ⇨ mem x e ⇨ mem y v) :=
    Cong.ball (.const c) fun y => (h.1.fst y).imp ((Cong.mem .id (.const e)).imp (.const _))
  have f : ∀ x, Cong (fun y => r x y ⇨ mem x e ⇨ mem y v) := fun x =>
    (h.1.snd x).imp ((Cong.const (mem x e)).imp (Cong.mem .id (.const v)))
  rw [mapsTo,U.ball_iff k]
  constructor
  · intro t x y m n
    obtain ⟨i,rfl⟩ := U.rep x
    obtain ⟨j,rfl⟩ := U.rep y
    have l := (U.ball_iff (f i)).mp (t i m) j n
    rw [U.imp,U.imp,h.2] at l
    exact l
  · intro t i m
    apply (U.ball_iff (f i)).mpr
    intro j n
    rw [U.imp,U.imp,h.2]
    exact t _ _ m n

theorem pre_iff (h : U.represents₂ R r) :
    U.yes (preOpen a c d r v z) ↔
    ∃ e, e ∈ U.read d ∧ U.read z ∈ e ∧
      ∀ x y, x ∈ U.read a → y ∈ U.read c → R x y → x ∈ e → y ∈ U.read v := by
  have k : Cong (fun e => mem z e ⊓ mapsTo a c r e v) :=
    (Cong.mem (.const z) .id).inf (maps_cong .id (.const v))
  rw [preOpen,U.bex_iff k,U.ex_read]
  apply exists_congr
  intro e
  rw [U.inf,U.maps_iff h]
  rfl

theorem local_iff (h : U.represents₂ R r) :
    U.yes (ball a fun x => ball c (localTest a c d r x)) ↔
    Local (U.read a) (U.read c) (U.read d) R := by
  have t : Cong (fun x => ball c (localTest a c d r x)) :=
    Cong.ball (.const c) (lt_left h.1)
  have k : ∀ x y, Cong (fun v => mem y v ⇨ preOpen a c d r v x) := fun x y =>
    (Cong.mem (.const y) .id).imp (Cong.bex (.const d) fun e =>
      (Cong.const (mem x e)).inf (maps_cong (.const e) .id))
  rw [U.ball_iff t]
  constructor
  · intro f x y m n u v i j
    obtain ⟨s,rfl⟩ := U.rep x
    obtain ⟨w,rfl⟩ := U.rep y
    obtain ⟨l,rfl⟩ := U.rep v
    have f' := (U.ball_iff (lt_right h.1 s)).mp (f s m) w n
    have f'' := U.imp.mp f' ((h.2 _ _).mpr u)
    exact (U.pre_iff h).mp (U.imp.mp ((U.ball_iff (k s w)).mp f'' l i) j)
  · intro f s m
    apply (U.ball_iff (lt_right h.1 s)).mpr
    intro w n
    apply U.imp.mpr
    intro u
    apply (U.ball_iff (k s w)).mpr
    intro l i
    apply U.imp.mpr
    intro j
    exact (U.pre_iff h).mpr (f _ _ m n ((h.2 _ _).mp u) _ i j)

end Ultra
end
end BV
