import TorontoIndependence.Topology.TorontoNames
import TorontoIndependence.Topology.TorontoDense

/-!
# Points of the fixed ambient space

The initial ordinal and finitely many nonzero labels are the only data.
A missing label represents zero. A stage uses a subset of the indices.
-/

open Set Function TorontoRanks TorontoExtension
namespace TT
variable {I : Type 1}

@[ext] structure Pt (I : Type 1) where
  ord : Rk
  lab : I → Option I
  fin : {i | lab i ≠ none}.Finite

namespace Pt
variable {S T : Set I} {x y : Pt I} {i : I}

def root (a : Rk) : Pt I := ⟨a, fun _ => none, by simp⟩

def On (S : Set I) (x : Pt I) : Prop := ∀ i ∉ S, x.lab i = none

theorem On.mono (hx : On S x) (inc : S ⊆ T) : On T x :=
  fun i hi => hx i (fun h => hi (inc h))

theorem on_root (a : Rk) (S : Set I) : On S (root a) := fun _ _ => rfl
theorem root_inj : Injective (root (I := I)) := fun _ _ eq => congrArg ord eq

open Classical in
noncomputable def join (S : Set I) (x y : Pt I) : Pt I where
  ord := x.ord
  lab i := if i ∈ S then x.lab i else y.lab i
  fin := (x.fin.union y.fin).subset (by
    intro i hi
    simp only [mem_ofPred] at hi
    split at hi
    · exact Or.inl hi
    · exact Or.inr hi)

noncomputable def cut (S : Set I) (x : Pt I) := join S x (root x.ord)

@[simp] theorem ord_cut (S : Set I) (x : Pt I) : (cut S x).ord = x.ord := rfl
@[simp] theorem ord_join (S : Set I) (x y : Pt I) : (join S x y).ord = x.ord := rfl

theorem join_in (h : i ∈ S) (x y : Pt I) : (join S x y).lab i = x.lab i := by
  simp [join,h]
theorem join_out (h : i ∉ S) (x y : Pt I) : (join S x y).lab i = y.lab i := by
  simp [join,h]
theorem cut_in (h : i ∈ S) (x : Pt I) : (cut S x).lab i = x.lab i := join_in h _ _
theorem on_cut (S : Set I) (x : Pt I) : On S (cut S x) := fun _ h => join_out h _ _

theorem cut_eq (hx : On S x) : cut S x = x := by
  ext1
  · rfl
  funext j
  by_cases hj : j ∈ S
  · exact cut_in hj _
  · exact (on_cut _ _ _ hj).trans (hx _ hj).symm

@[simp] theorem cut_root (S : Set I) (a : Rk) : cut S (root a) = root a := cut_eq (on_root _ _)
@[simp] theorem cut_empty (x : Pt I) : cut ∅ x = root x.ord := by
  ext1
  · rfl
  exact funext fun j => on_cut _ _ j (notMem_empty j)

theorem cut_cut (h : S ⊆ T) (x : Pt I) : cut S (cut T x) = cut S x := by
  ext1
  · rfl
  funext j
  by_cases hj : j ∈ S
  · rw [cut_in hj,cut_in (h hj),cut_in hj]
  · rw [on_cut _ _ _ hj,on_cut S _ _ hj]

theorem cut_join (S : Set I) (x y : Pt I) : cut S (join S x y) = cut S x := by
  ext1
  · rfl
  funext j
  by_cases hj : j ∈ S
  · rw [cut_in hj,join_in hj,cut_in hj]
  · rw [on_cut _ _ _ hj,on_cut S _ _ hj]

theorem from_cut (h : cut S x = cut S y) (tails : ∀ j ∉ S, x.lab j = y.lab j) : x = y := by
  ext1
  · simpa using congrArg ord h
  funext j
  by_cases hj : j ∈ S
  · rw [← cut_in hj,h,cut_in hj]
  · exact tails _ hj

theorem from_insert (hx : On (insert i S) x) (hy : On (insert i S) y)
    (h : cut S x = cut S y) (tail : x.lab i = y.lab i) : x = y := by
  apply from_cut h
  intro j hj
  by_cases ji : j = i
  · exact ji.symm ▸ tail
  have out : j ∉ insert i S := fun e => ji (e.resolve_right hj)
  rw [hx _ out,hy _ out]

open Classical in
noncomputable def put (i : I) (x : Pt I) (v : Option I) : Pt I where
  ord := x.ord
  lab j := if j = i then v else x.lab j
  fin := (x.fin.insert i).subset (by
    intro j hj
    by_cases he : j = i
    · exact Or.inl he
    · exact Or.inr (by simpa [he] using hj))

@[simp] theorem at_put (i : I) (x : Pt I) (v : Option I) : (put i x v).lab i = v := by
  simp [put]
theorem off_put {j : I} (h : j ≠ i) (x : Pt I) (v : Option I) :
    (put i x v).lab j = x.lab j := by simp [put,h]

theorem cut_put (hi : i ∉ S) (x : Pt I) (v : Option I) : cut S (put i x v) = cut S x := by
  ext1
  · rfl
  funext j
  by_cases hj : j ∈ S
  · rw [cut_in hj,off_put (show j ≠ i from fun e => hi (e ▸ hj)),cut_in hj]
  · rw [on_cut _ _ _ hj,on_cut S _ _ hj]

theorem on_put (hx : On S x) (i : I) (v : Option I) : On (insert i S) (put i x v) := by
  intro j h
  rw [off_put (show j ≠ i from fun e => h (Or.inl e))]
  exact hx j fun e => h (Or.inr e)

end Pt

open Pt
structure Acts (S : Set I) (g : Pt I ≃ Pt I) : Prop where
  crop : ∀ x, cut S (g x) = g (cut S x)
  tail : ∀ x j, j ∉ S → (g x).lab j = x.lab j

namespace Acts
variable {S T : Set I} {g h : Pt I ≃ Pt I}

theorem preserves (a : Acts S g) {x : Pt I} (hx : On S x) : On S (g x) :=
  fun j hj => (a.tail _ _ hj).trans (hx j hj)

theorem mono (a : Acts S g) (inc : S ⊆ T) : Acts T g := by
  refine ⟨fun x => from_cut (S := S) ?_ ?_, fun x j hj => a.tail x j fun e => hj (inc e)⟩
  · rw [cut_cut inc,a.crop,a.crop (cut T x),cut_cut inc]
  · intro j hj
    rw [a.tail _ _ hj]
    by_cases k : j ∈ T
    · rw [cut_in k,cut_in k,a.tail _ _ hj]
    · rw [on_cut _ _ _ k,on_cut T _ _ k]

theorem symm (a : Acts S g) : Acts S g.symm := by
  refine ⟨fun x => ?_,fun x j hj => ?_⟩
  · apply g.injective
    rw [← a.crop,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · simpa using (a.tail (g.symm x) j hj).symm

theorem trans (a : Acts S g) (b : Acts S h) : Acts S (g.trans h) := by
  refine ⟨fun x => ?_,fun x j hj => ?_⟩
  · simp only [Equiv.trans_apply,b.crop,a.crop]
  · exact (b.tail _ _ hj).trans (a.tail _ _ hj)

theorem id (S : Set I) : Acts S (Equiv.refl _) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

end Acts
end TT
