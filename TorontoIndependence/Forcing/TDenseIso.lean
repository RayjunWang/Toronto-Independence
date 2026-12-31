import TorontoIndependence.Forcing.TAtoms

/-!
# From one factor to a product

The two posets share their bit coordinates. Their other coordinates
have the two dense tree representations. Coding the nonempty entries
by the same finite words identifies dense suborders.
-/
open Set Function
namespace TT.Tree
universe u v
variable {P R : Type u} {α β : Type v} {K J : Type u}
variable [PartialOrder P] [PartialOrder R] [PartialOrder α] [PartialOrder β]
variable [OrderBot α] [OrderBot β]

structure Decomp (K J P : Type u) (α : Type v) [PartialOrder P]
    [PartialOrder α] [OrderBot α] where
  base : P → Bits K
  row : P → J → α
  fin : ∀ p, {j | row p j ≠ ⊥}.Finite
  order : ∀ p q, p ≤ q ↔ base p ≤ base q ∧ ∀ j, row p j ≤ row q j
  make : ∀ b : Bits K, ∀ a : J → α, {j | a j ≠ ⊥}.Finite →
    ∃ p, base p = b ∧ row p = a

def Both (L : Decomp K J P α) (M : Decomp K J R β)
    (f : List ℕ → α) (g : List ℕ → β) (p : P) (q : R) :=
  L.base p = M.base q ∧ ∀ j, ∃ s, L.row p j = f s ∧ M.row q j = g s

variable {L : Decomp K J P α} {M : Decomp K J R β} {f : List ℕ → α} {g : List ℕ → β}

theorem Both.flip {p : P} {q : R} (h : Both L M f g p q) : Both M L g f q p := by
  refine ⟨h.1.symm,fun i => ?_⟩
  obtain ⟨s,a,b⟩ := h.2 i
  exact ⟨s,b,a⟩

theorem cover (L : Decomp K J P α) (M : Decomp K J R β)
    (cf : Codes f) (cg : Codes g) (p : P) :
    ∃ p' ≥ p, ∃ q, Both L M f g p' q := by
  classical
  choose z hz using fun j => cf.dense (L.row p j)
  let s := fun j => if L.row p j = ⊥ then [] else z j
  have fin : {j | f (s j) ≠ ⊥}.Finite := by
    apply (L.fin p).subset
    intro j e h
    exact e (by simp [s,h,cf.root])
  have fin' : {j | g (s j) ≠ ⊥}.Finite := by
    apply (L.fin p).subset
    intro j e h
    exact e (by simp [s,h,cg.root])
  obtain ⟨p',hp,rp⟩ := L.make (L.base p) _ fin
  obtain ⟨q,hq,rq⟩ := M.make (L.base p) _ fin'
  refine ⟨p',(L.order _ _).mpr ⟨hp.symm.le,?_⟩,q,hp.trans hq.symm,fun j =>
    ⟨s j,congrFun rp _,congrFun rq _⟩⟩
  intro j
  rw [rp]
  by_cases h : L.row p j = ⊥
  · rw [h]
    exact bot_le
  · simpa [s,h] using hz j

theorem Both.order (cf : Codes f) (cg : Codes g) {p p' : P} {q q' : R}
    (a : Both L M f g p q) (b : Both L M f g p' q') : p ≤ p' ↔ q ≤ q' := by
  rw [L.order,M.order,a.1,b.1]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  obtain ⟨s,ps,qs⟩ := a.2 j
  obtain ⟨t,pt,qt⟩ := b.2 j
  rw [ps,qs,pt,qt,cf.order,cg.order]

def DenseIso (P R : Type u) [PartialOrder P] [PartialOrder R] :=
  ∃ A : Set P, ∃ B : Set R, (∀ p, ∃ q ∈ A, p ≤ q) ∧
    (∀ p, ∃ q ∈ B, p ≤ q) ∧ Nonempty (A ≃o B)

theorem dense_iso (L : Decomp K J P α) (M : Decomp K J R β) (cf : Codes f) (cg : Codes g) :
    DenseIso P R := by
  let A := {p | ∃ q, Both L M f g p q}
  let B := {q | ∃ p, Both L M f g p q}
  refine ⟨A,B,?_,?_,?_⟩
  · intro p
    obtain ⟨p',pp,e⟩ := cover L M cf cg p
    exact ⟨p',e,pp⟩
  · intro q
    obtain ⟨q',qq,p,e⟩ := cover M L cg cf q
    exact ⟨q',⟨p,e.flip⟩,qq⟩
  · choose F hF using fun p : A => p.property
    let e : A → B := fun p => ⟨F p,p.val,hF p⟩
    have ord : ∀ p p', e p ≤ e p' ↔ p ≤ p' :=
      fun p p' => (Both.order cf cg (hF p) (hF p')).symm
    have inj : Injective e := fun p p' h =>
      le_antisymm ((ord _ _).mp h.le) ((ord _ _).mp h.ge)
    have sur : Surjective e := by
      intro q
      obtain ⟨p,m⟩ := q.property
      let a : A := ⟨p,q,m⟩
      exact ⟨a,Subtype.ext <| le_antisymm ((Both.order cf cg (hF a) m).mp le_rfl)
        ((Both.order cf cg m (hF a)).mp le_rfl)⟩
    exact ⟨⟨Equiv.ofBijective e ⟨inj,sur⟩,ord _ _⟩⟩

end TT.Tree
