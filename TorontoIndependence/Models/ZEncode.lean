import TorontoIndependence.Models.ZTarget
import TorontoIndependence.Topology.TorontoGCH
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Alignment with the type-theoretic question

The full cumulative universe ZFSet contains a set coding every small
type, and its subsets code *all* subsets of that type. This part of
the argument uses no forcing.
-/
namespace Sets
open Function
universe u
noncomputable section

structure Code (X : ZFSet.{u}) (I : Type u) where
  val : I → ZFSet.{u}
  inj : Injective val
  enumerate : ∀ z, z ∈ X ↔ ∃ i, val i = z

namespace Code
variable {X Y T : ZFSet.{u}} {I K : Type u}

def ofType (I : Type u) : Σ X, Code X I :=
  let f : I → ZFSet := fun i => (Ordinal.typein WellOrderingRel i).toZFSet
  ⟨ZFSet.range f,f,Ordinal.toZFSet_injective.comp (Ordinal.typein_injective _),
    fun _ => ZFSet.mem_range⟩

def ofSet (X : ZFSet.{u}) : Code X (Shrink.{u} X) where
  val i := ((equivShrink.{u} X).symm i).val
  inj := Subtype.val_injective.comp (equivShrink.{u} X).symm.injective
  enumerate z := by
    constructor
    · intro m
      exact ⟨(equivShrink.{u} X) ⟨z,m⟩,by simp⟩
    · rintro ⟨i,rfl⟩
      exact ((equivShrink.{u} X).symm i).property

variable (e : Code X I)

theorem inside (i : I) : e.val i ∈ X := (e.enumerate _).mpr ⟨i,rfl⟩

def image (S : Set I) : ZFSet := ZFSet.range fun i : S => e.val i

def pull (A : ZFSet.{u}) : Set I := {i | e.val i ∈ A}

theorem image_sub (S : Set I) : IsSub (e.image S) X := by
  intro z h
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
  exact e.inside i

@[simp] theorem mem_image {i : I} {S : Set I} : e.val i ∈ e.image S ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j,v⟩ := ZFSet.mem_range.mp h
    exact e.inj v ▸ j.property
  · exact fun h => ZFSet.mem_range.mpr ⟨⟨i,h⟩,rfl⟩

@[simp] theorem pull_image (S : Set I) : e.pull (e.image S) = S := Set.ext fun _ => e.mem_image

theorem image_pull {A : ZFSet.{u}} (h : IsSub A X) : e.image (e.pull A) = A := by
  apply ZFSet.ext
  intro z
  constructor
  · intro m
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp m
    exact i.property
  · intro m
    obtain ⟨i,rfl⟩ := (e.enumerate z).mp (h z m)
    exact e.mem_image.mpr m

theorem image_eq {S : Set I} {A : ZFSet.{u}} (sub : IsSub A X)
    (k : ∀ i, i ∈ S ↔ e.val i ∈ A) : e.image S = A := by
  have t : S = e.pull A := Set.ext k
  rw [t,e.image_pull sub]

def onSet (S : Set I) : Code (e.image S) S where
  val i := e.val i.val
  inj := e.inj.comp Subtype.val_injective
  enumerate _ := ZFSet.mem_range

theorem univ : e.image Set.univ = X :=
  e.image_eq (fun _ m => m) (fun i => iff_of_true (Set.mem_univ i) (e.inside i))

theorem ordered_iff {t x y : ZFSet.{u}} : Ordered t x y ↔ t = ZFSet.pair x y := by
  have eq {p u v : ZFSet.{u}} : Pair p u v ↔ p = ({u,v} : ZFSet) :=
    ⟨fun h => ZFSet.ext fun z => (h z).trans ZFSet.mem_pair.symm,
      by rintro rfl; exact fun _ => ZFSet.mem_pair⟩
  simp only [Ordered,eq]
  constructor
  · rintro ⟨a,b,rfl,rfl,rfl⟩
    rw [ZFSet.pair_eq_singleton]
    rfl
  · rintro rfl
    exact ⟨_,_,rfl,rfl,by rw [ZFSet.pair_eq_singleton]; rfl⟩

theorem edge_iff {g x y : ZFSet.{u}} : Edge g x y ↔ ZFSet.pair x y ∈ g := by
  simp only [Edge,ordered_iff]
  exact ⟨by rintro ⟨t,h,rfl⟩; exact h,fun h => ⟨_,h,rfl⟩⟩

end Code
end
end Sets
