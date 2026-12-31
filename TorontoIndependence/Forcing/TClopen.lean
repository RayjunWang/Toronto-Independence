import TorontoIndependence.Forcing.TNice

/-!
# Clopen basis and a comparison test for every finite power
-/
open Set Function TorontoRanks Topology Filter TorontoHS
namespace TT
universe u

variable {J : Type u} {b : Rk → J → Bool}

def Compares (b : Rk → J → Bool) :=
  ∀ n : ℕ, ∀ x : Rk → Fin n → Rk, ∀ F : Rk → Finset J,
    ∃ a c, a < c ∧ ∀ j, ∀ i ∈ F c, b (x a j) i = b (x c j) i

variable [TopologicalSpace Rk]

theorem basic (top : IsInducing b) {a : Rk} {U : Set Rk} (hu : U ∈ 𝓝 a) :
    ∃ F : Finset J, ∀ x, (∀ i ∈ F, b x i = b a i) → x ∈ U := by
  rw [top.nhds_eq_comap,mem_comap] at hu
  obtain ⟨V,hv,sub⟩ := hu
  rw [nhds_pi,Filter.mem_pi] at hv
  obtain ⟨F,fin,W,hw,inc⟩ := hv
  refine ⟨fin.toFinset,?_⟩
  intro x agree
  apply sub
  apply inc
  intro i hi
  change b x i ∈ W i
  rw [agree i (fin.mem_toFinset.mpr hi)]
  exact mem_of_mem_nhds (hw i)

theorem clopens (top : IsInducing b) :
    TopologicalSpace.IsTopologicalBasis {U : Set Rk | IsClopen U} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ h => IsClopen.isOpen h) ?_
  intro a U mem op
  obtain ⟨F,sub⟩ := basic top (op.mem_nhds mem)
  let V := fun i : F => (fun x => b x i.val) ⁻¹' {b a i.val}
  have h : ∀ i, IsClopen (V i) := fun i =>
    (isClopen_discrete _).preimage ((continuous_apply i.val).comp top.continuous)
  refine ⟨⋂ i, V i,isClopen_iInter_of_finite h,mem_iInter.mpr (fun _ => rfl),?_⟩
  intro x hx
  exact sub x fun i hi => mem_iInter.mp hx ⟨i,hi⟩

theorem basic_power (top : IsInducing b) {n : ℕ} {x : Fin n → Rk}
    {U : Set (Fin n → Rk)} (hu : U ∈ 𝓝 x) :
    ∃ F : Finset J, ∀ y : Fin n → Rk, (∀ j, ∀ i ∈ F, b (y j) i = b (x j) i) → y ∈ U := by
  rw [nhds_pi,Filter.mem_pi] at hu
  obtain ⟨S,_,V,hv,inc⟩ := hu
  choose F sub using fun j => basic top (hv j)
  have fin : (⋃ j, (F j : Set J)).Finite := finite_iUnion (fun j => (F j).finite_toSet)
  refine ⟨fin.toFinset,?_⟩
  intro y eq
  apply inc
  intro j _
  exact sub j _ fun i hi => eq j i (fin.mem_toFinset.mpr (mem_iUnion.mpr ⟨j,hi⟩))

theorem Compares.hs (h : Compares b) (top : IsInducing b) (n : ℕ) : HS (Fin n → Rk) := by
  apply of_no_left
  intro x sep
  choose U hu miss using sep
  choose F sub using fun a => basic_power top (hu a)
  obtain ⟨a,c,lt,e⟩ := h n x F
  exact miss c a lt (sub c _ e)

end TT
