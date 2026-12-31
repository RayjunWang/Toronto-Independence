import TorontoIndependence.Models.ZEncodeMap

/-!
# Coding and decoding arbitrary topologies
-/
namespace Sets.Code
universe u
noncomputable section
variable {X T : ZFSet.{u}} {I : Type u} (e : Code X I)

@[instance_reducible] def realize (t : Sets.Topology X T) : TopologicalSpace I where
  IsOpen S := e.image S ∈ T
  isOpen_univ := e.univ.symm ▸ t.full
  isOpen_inter := by
    intro S V m n
    obtain ⟨w,h,k⟩ := t.inter _ _ m n
    have eq : e.image (S ∩ V) = w := by
      apply e.image_eq (t.subsets w h)
      intro i
      rw [k,e.mem_image,e.mem_image]
      rfl
    exact eq.symm ▸ h
  isOpen_sUnion := by
    intro A m
    let F := ZFSet.range fun S : A => e.image S
    have sub : IsSub F T := by
      intro u v
      obtain ⟨S,rfl⟩ := ZFSet.mem_range.mp v
      exact m _ S.property
    obtain ⟨w,h,k⟩ := t.union F sub
    have eq : e.image (⋃₀ A) = w := by
      apply e.image_eq (t.subsets w h)
      intro i
      rw [k,Set.mem_sUnion]
      constructor
      · rintro ⟨S,s,q⟩
        exact ⟨e.image S,ZFSet.mem_range.mpr ⟨⟨S,s⟩,rfl⟩,e.mem_image.mpr q⟩
      · rintro ⟨v,p,q⟩
        obtain ⟨S,rfl⟩ := ZFSet.mem_range.mp p
        exact ⟨_,S.property,e.mem_image.mp q⟩
    exact eq.symm ▸ h

variable [TopologicalSpace I]

def Matches (T : ZFSet.{u}) := ∀ S : Set I, e.image S ∈ T ↔ IsOpen S

def family := ZFSet.sep (fun z => IsOpen (e.pull z)) (ZFSet.powerset X)

theorem in_family {z : ZFSet.{u}} :
    z ∈ e.family ↔ IsSub z X ∧ IsOpen (e.pull z) := by
  rw [family,ZFSet.mem_sep,ZFSet.mem_powerset,ZFSet.subset_def]
  rfl

theorem matches_family : e.Matches e.family := by
  intro S
  rw [e.in_family,e.pull_image]
  exact and_iff_right (e.image_sub S)

theorem topo_family : Sets.Topology X e.family := by
  refine ⟨fun u h => (e.in_family.mp h).1,?_,?_,?_,?_⟩
  · have t : Sets.IsEmpty (∅ : ZFSet.{u}) := ZFSet.notMem_empty
    have k : e.pull ∅ = ∅ := Set.eq_empty_of_forall_notMem (fun _ => ZFSet.notMem_empty _)
    exact ⟨∅,e.in_family.mpr ⟨fun z h => False.elim (t z h),by rw [k]; exact isOpen_empty⟩,t⟩
  · have h := (e.matches_family _).mpr isOpen_univ
    rw [e.univ] at h
    exact h
  · intro a b m n
    obtain ⟨s,u⟩ := e.in_family.mp m
    obtain ⟨_,v⟩ := e.in_family.mp n
    refine ⟨a ∩ b,e.in_family.mpr ⟨fun z h => s _ (ZFSet.mem_inter.mp h).1,?_⟩,
      fun _ => ZFSet.mem_inter⟩
    have eq : e.pull (a ∩ b) = e.pull a ∩ e.pull b := Set.ext fun _ => ZFSet.mem_inter
    rw [eq]
    exact u.inter v
  · intro A s
    refine ⟨(ZFSet.sUnion A),e.in_family.mpr ⟨?_,?_⟩,fun _ => ZFSet.mem_sUnion⟩
    · intro z h
      obtain ⟨a,m,n⟩ := ZFSet.mem_sUnion.mp h
      exact (e.in_family.mp (s a m)).1 z n
    · have eq : e.pull (ZFSet.sUnion A) = ⋃ a : A, e.pull a.val := by
        ext i
        exact ⟨fun h => by
          obtain ⟨z,m,n⟩ := ZFSet.mem_sUnion.mp h
          exact Set.mem_iUnion.mpr ⟨⟨z,m⟩,n⟩,
          fun h => by
            obtain ⟨z,m⟩ := Set.mem_iUnion.mp h
            exact ZFSet.mem_sUnion.mpr ⟨_,z.property,m⟩⟩
      rw [eq]
      exact isOpen_iUnion fun a => (e.in_family.mp (s _ a.property)).2

theorem Matches.pull_open {e : Code X I} (h : e.Matches T) (t : Sets.Topology X T)
    {u : ZFSet.{u}} (m : u ∈ T) : IsOpen (e.pull u) :=
  (h _).mp (by rw [e.image_pull (t.subsets u m)]; exact m)

end
end Sets.Code
