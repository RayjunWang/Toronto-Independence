/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
The TorontoSpace class below restates the declaration in
FormalConjectures/Wikipedia/Toronto.lean with an explicit universe.
The remaining development proves the cardinal obstruction and the
implication from GCH using only the individual Mathlib imports below.
-/
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.TransferInstance
open Set Cardinal Function
universe u

/-!
The affirmative implication under the generalized continuum hypothesis.
The class has the same field and universe as in the problem specification.
No assumption about cardinal exponentiation is used up to the final theorem.
-/

namespace Toronto

variable (X : Type u) [TopologicalSpace X]

class TorontoSpace where
  toronto : ∀ ⦃Y : Set X⦄, #Y = #X → Y ≃ₜ X

def isoPts : Set X := {x | IsOpen ({x} : Set X)}

variable {X}

theorem isolated_preimage {A : Set X} {x : X} (hx : x ∈ A)
    {V : Set X} (ho : IsOpen V) (hv : x ∈ V) (he : ∀ y ∈ A, y ∈ V → y = x) :
    IsOpen ({⟨x,hx⟩} : Set A) := by
  have e : (Subtype.val : A → X) ⁻¹' V = {⟨x,hx⟩} := by
    ext y
    exact ⟨fun h => Subtype.ext (he y y.property h), fun h => by
      rw [mem_singleton_iff.mp h]
      exact hv⟩
  exact e ▸ ho.preimage continuous_subtype_val

theorem transport_iso {Y : Type u} [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} (hx : x ∈ isoPts X) : e x ∈ isoPts Y := by
  have h := e.isOpenMap _ hx
  rw [image_singleton] at h
  exact h

variable (X) [T2Space X] [TorontoSpace X] [Infinite X]

theorem nonempty_iso : (isoPts X).Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, ho, hp, hu, hv, hd⟩ := t2_separation hxy
  have aux : ∀ (W : Set X) (a : X), IsOpen W → a ∈ W →
      #↥(Wᶜ) = #X → (isoPts X).Nonempty := by
    intro W a hw ha hwc
    let Y := insert a (Wᶜ)
    have hy : #Y = #X := le_antisymm (mk_set_le Y)
      (hwc ▸ mk_le_mk_of_subset (subset_insert a (Wᶜ)))
    let e := TorontoSpace.toronto hy
    exact ⟨_, transport_iso e (isolated_preimage (mem_insert a _) hw ha
      (fun z hz hz' => (mem_insert_iff.mp hz).resolve_right fun h => h hz'))⟩
  rcases (mk_set_le Uᶜ).eq_or_lt with h | h
  · exact aux U x ho hu h
  rcases (mk_set_le Vᶜ).eq_or_lt with k | k
  · exact aux V y hp hv k
  have l := (mk_union_le Uᶜ Vᶜ).trans_lt (add_lt_of_lt (aleph0_le_mk X) h k)
  rw [← compl_inter, hd.inter_eq, compl_empty, mk_univ] at l
  exact (lt_irrefl _ l).elim


theorem dense_iso : Dense (isoPts X) := by
  have hh : #↥(closure (isoPts X)) = #X := by
    refine (mk_set_le _).eq_or_lt.resolve_right ?_
    intro hsmall
    let e := (TorontoSpace.toronto (mk_compl_of_infinite _ hsmall)).symm
    obtain ⟨x, hx⟩ := nonempty_iso X
    have ho := isClosed_closure.isOpen_compl.isOpenMap_subtype_val _ (transport_iso e hx)
    rw [image_singleton] at ho
    exact (e x).property (subset_closure (s := isoPts X) ho)
  let e := TorontoSpace.toronto hh
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨y, hy⟩
  obtain ⟨V,hv,he⟩ := isOpen_induced_iff.mp (hu.preimage e.continuous)
  have hmem : (e.symm y).val ∈ V := by
    change e.symm y ∈ (Subtype.val : closure (isoPts X) → X) ⁻¹' V
    rw [he]
    simpa using hy
  obtain ⟨x,hx,hxi⟩ := mem_closure_iff.mp (e.symm y).property _ hv hmem
  let t : closure (isoPts X) := ⟨x,subset_closure hxi⟩
  refine ⟨e t, ?_, transport_iso e ?_⟩
  · change t ∈ e ⁻¹' U
    rw [← he]
    exact hx
  · exact isolated_preimage t.property hxi rfl (fun z _ hz => hz)

theorem infinite_iso : Infinite (isoPts X) := by
  rw [infinite_coe_iff, ← Set.not_finite]
  intro h
  have he := dense_iff_closure_eq.mp (dense_iso X)
  rw [h.isClosed.closure_eq] at he
  rw [he] at h
  exact infinite_univ h

omit [T2Space X] [Infinite X] in
theorem small_iso (h : ¬ DiscreteTopology X) : #↥(isoPts X) < #X := by
  refine (mk_set_le _).lt_of_ne fun he => h ?_
  have : DiscreteTopology (isoPts X) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun t => ?_
    exact isolated_preimage t.property t.property rfl (fun z _ hz => hz)
  exact (TorontoSpace.toronto he).discreteTopology


omit [T2Space X] in
/-- There are 2^κ different full-sized sets containing all isolated points. -/
theorem many_sets (h : ¬ DiscreteTopology X) :
    ∃ A : Set X → Set X, Injective A ∧ (∀ S, isoPts X ⊆ A S) ∧
      ∀ S, #↥(A S) = #X := by
  have hm : #(X ⊕ X) = #↥((isoPts X)ᶜ) := by
    rw [mk_sum, lift_id, add_eq_self (aleph0_le_mk X),
      mk_compl_of_infinite _ (small_iso X h)]
  obtain ⟨e⟩ := Cardinal.eq.mp hm
  let L : X → X := fun x => (e (.inl x)).val
  let R : X → X := fun x => (e (.inr x)).val
  let A : Set X → Set X := fun S => isoPts X ∪ range L ∪ R '' S
  have hR : ∀ x S, R x ∈ A S ↔ x ∈ S := by
    intro x S
    constructor
    · rintro ((hiso | ⟨y,hy⟩) | ⟨y,hys,hy⟩)
      · exact ((e (.inr x)).property hiso).elim
      · have : Sum.inl y = (Sum.inr x : X ⊕ X) := e.injective (Subtype.ext hy)
        contradiction
      · have : Sum.inr y = (Sum.inr x : X ⊕ X) := e.injective (Subtype.ext hy)
        exact Sum.inr.inj this ▸ hys
    · exact fun hx => Or.inr ⟨x,hx,rfl⟩
  refine ⟨A, fun S T he => ?_, fun S x hx => Or.inl (Or.inl hx), fun S => ?_⟩
  · ext x
    rw [← hR x S, ← hR x T, he]
  · refine le_antisymm (mk_set_le _) ?_
    let f : X → A S := fun x => ⟨L x, Or.inl (Or.inr ⟨x, rfl⟩)⟩
    exact mk_le_of_injective (f := f) (fun _ _ he =>
      Sum.inl.inj (e.injective (Subtype.ext (congrArg (Subtype.val : A S → X) he))))

theorem iso_in_dense {A : Set X} (ha : isoPts X ⊆ A)
    {x : A} (hx : x ∈ isoPts A) : x.val ∈ isoPts X := by
  obtain ⟨V,hv,he⟩ := isOpen_induced_iff.mp (show IsOpen ({x} : Set A) from hx)
  have hmem : x.val ∈ V := by
    change x ∈ (Subtype.val : A → X) ⁻¹' V
    rw [he]
    exact mem_singleton x
  obtain ⟨y,hy,hyi⟩ := dense_iff_inter_open.mp (dense_iso X) _ hv ⟨_,hmem⟩
  have hy' : (⟨y,ha hyi⟩ : A) ∈ (Subtype.val : A → X) ⁻¹' V := hy
  rw [he, mem_singleton_iff] at hy'
  rw [← hy']
  exact hyi


/-- Necessary cardinal inequality, without any extra hypothesis. -/
theorem bound (h : ¬ DiscreteTopology X) : (2 : Cardinal.{u}) ^ #X ≤ (2 : Cardinal.{u}) ^ #↥(isoPts X) := by
  obtain ⟨A, hA, hs, hm⟩ := many_sets X h
  let e (S : Set X) : X ≃ₜ A S := (TorontoSpace.toronto (hm S)).symm
  let f (S : Set X) : X → X := Subtype.val ∘ (e S)
  have hf (S : Set X) : Continuous (f S) :=
    continuous_subtype_val.comp (e S).continuous
  have hr (S : Set X) : range (f S) = A S := by
    unfold f
    rw [range_comp, (e S).surjective.range_eq,
      image_univ, Subtype.range_coe]
  let r (S : Set X) : isoPts X → isoPts X := fun x =>
    ⟨f S x, iso_in_dense X (hs S) (transport_iso (e S) x.property)⟩
  have hi : Injective r := by
    intro S T he
    have hst : f S = f T := by
      apply Continuous.ext_on (dense_iso X) (hf S) (hf T)
      intro x hx
      exact congrArg (Subtype.val : isoPts X → X) (congrFun he ⟨x,hx⟩)
    apply hA
    rw [← hr, ← hr, hst]
  have := infinite_iso X
  rw [← mk_set, ← power_self_eq (aleph0_le_mk (isoPts X)), power_def]
  exact mk_le_of_injective hi

omit [Infinite X] in
theorem discrete_of_GCH (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) :
    DiscreteTopology X := by
  rcases finite_or_infinite X with h | h
  · infer_instance
  · by_contra hd
    have := infinite_iso X
    have hc := bound X hd
    rw [gch _ (aleph0_le_mk (isoPts X))] at hc
    exact (cantor #X).not_ge (hc.trans (Order.succ_le_of_lt (small_iso X hd)))

end Toronto
