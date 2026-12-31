import TorontoIndependence.Models.ZNames

/-!
# Mixing and the maximum principle

A maximal antichain is chosen in the algebra, even when the quantifier
ranges over the larger type of all names. No external generic filter is
used in this argument.
-/
open Set
namespace BV
universe u v
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

def Antichain (A : Set B) := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a ⊓ b ≤ ⊥

theorem refineSup {I : Type v} (f : I → B) :
    ∃ A : Set B, Antichain A ∧ (∀ a ∈ A, ∃ i, a ≤ f i) ∧ (⨆ i, f i) ≤ sSup A := by
  let S := {A : Set B | Antichain A ∧ ∀ a ∈ A, a ≠ ⊥ ∧ ∃ i, a ≤ f i}
  have closed : ∀ c ⊆ S, IsChain (fun x y => x ⊆ y) c → ∃ d ∈ S, ∀ s ∈ c, s ⊆ d := by
    intro c cs hc
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    · intro a ha b hb ne
      obtain ⟨s,sc,as⟩ := mem_sUnion.mp ha
      obtain ⟨t,tc,bt⟩ := mem_sUnion.mp hb
      obtain ⟨v,vc,sv,tv⟩ := hc.directedOn s sc t tc
      exact (cs vc).1 a (sv as) b (tv bt) ne
    · intro a ha
      obtain ⟨s,sc,as⟩ := mem_sUnion.mp ha
      exact (cs sc).2 a as
  obtain ⟨A,mx⟩ := zorn_subset S closed
  have good : A ∈ S := mx.prop
  refine ⟨A,good.1,fun a ha => (good.2 a ha).2,iSup_le fun i => ?_⟩
  apply byParts (sSup A) (fun _ _ h => h)
  intro p h n
  by_cases z : p = ⊥
  · exact z.le.trans bot_le
  have dis : ∀ a ∈ A, p ⊓ a ≤ ⊥ := fun _ ha =>
    clash (inf_le_right.trans (le_sSup ha)) (inf_le_left.trans n)
  have ext : insert p A ∈ S := by
    constructor
    · intro a ha b hb ne
      rcases mem_insert_iff.mp ha with rfl|as <;> rcases mem_insert_iff.mp hb with rfl|bs
      · exact False.elim (ne rfl)
      · exact dis _ bs
      · rw [inf_comm]; exact dis _ as
      · exact good.1 _ as _ bs ne
    · intro a ha
      rcases mem_insert_iff.mp ha with rfl|ha
      · exact ⟨z,i,h⟩
      · exact good.2 a ha
  have e : A = insert p A := mx.eq_of_le ext (subset_insert _ _)
  exact le_sSup (show p ∈ A from e.symm ▸ mem_insert _ _)

namespace Name

def mix (A : Set B) (x : A → Name B) : Name B :=
  mk (Σ a : A, (x a).idx) (fun i => i.1.val ⊓ (x i.1).wt i.2)
    (fun i => (x i.1).sub i.2)

theorem mixes {A : Set B} (h : Antichain A) (x : A → Name B) (a : A) :
    a.val ≤ equal (mix A x) (x a) := by
  apply eqI
  · rintro ⟨b,i⟩ p l t
    change p ≤ b.val ⊓ (x b).wt i at t
    by_cases e : a = b
    · subst b
      exact (t.trans inf_le_right).trans (child _ i)
    · exact (le_inf l (t.trans inf_le_left)).trans
        ((h _ a.property _ b.property (fun s => e (Subtype.ext s))).trans bot_le)
  · intro i p l t
    exact memI (y := mix A x) (⟨a,i⟩ : Σ b : A, (x b).idx) (le_inf l t) (eqR _ _)

def Cong (f : Name B → B) : Prop :=
  ∀ ⦃x y : Name B⦄ ⦃p : B⦄, p ≤ equal x y → p ≤ f x → p ≤ f y

theorem maximum {f : Name B → B} (h : Cong f) : ∃ y, (⨆ x, f x) ≤ f y := by
  obtain ⟨A,ha,hf,le⟩ := refineSup f
  choose x hx using fun a : A => hf a.val a.property
  exact ⟨mix A x, le.trans (sSup_le fun a m =>
    h (sym (mixes ha x ⟨a,m⟩)) (hx ⟨a,m⟩))⟩

theorem Cong.neg {f : Name B → B} (h : Cong f) : Cong (fun x => (f x)ᶜ) := by
  intro x y p e n
  apply negI
  intro q l k
  exact clash (h (sym (l.trans e)) k) (l.trans n)

theorem minimum {f : Name B → B} (h : Cong f) : ∃ y, f y ≤ ⨅ x, f x := by
  obtain ⟨y,k⟩ := maximum h.neg
  rw [← compl_iInf] at k
  exact ⟨y,compl_le_compl_iff_le.mp k⟩

end Name
end
end BV
