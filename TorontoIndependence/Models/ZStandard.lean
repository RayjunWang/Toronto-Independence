import TorontoIndependence.Models.ZAlignment
import TorontoIndependence.Models.ZToronto

/-!
# The full universe as a standard interpretation

Use external choice to collect witnesses on a small domain. This
works even for predicates which are not first-order definable.
-/
namespace Sets
open Cardinal
universe u

theorem standard_choice (A : ZFSet.{u}) (k : ∀ x, x ∈ A → ∃ y, y ∈ x) :
    ∃ g, ChoiceGraph A g := by
  choose f h using fun x : A => k x x.property
  let g := ZFSet.range fun x : A => ZFSet.pair x.val (f x)
  refine ⟨g,?_,?_⟩
  · intro t m
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp m
    exact ⟨_,_,x.property,h x,Code.ordered_iff.mpr rfl⟩
  · intro x m
    let i : A := ⟨x,m⟩
    refine ⟨f i,h i,Code.edge_iff.mpr (ZFSet.mem_range.mpr ⟨i,rfl⟩),?_⟩
    intro z k
    obtain ⟨j,t⟩ := ZFSet.mem_range.mp (Code.edge_iff.mp k)
    obtain ⟨e,d⟩ := ZFSet.pair_inj.mp t
    have s : j = i := Subtype.ext e
    exact d.symm.trans (congrArg f s)

theorem standard_zfc : ZFC ZFSet.{u} := by
  refine ⟨ZFSet.ext,⟨∅,ZFSet.notMem_empty⟩,
    fun a b => ⟨{a,b},fun _ => ZFSet.mem_pair⟩,
    fun a => ⟨a.sUnion,fun _ => ZFSet.mem_sUnion⟩,
    fun a => ⟨a.powerset,fun _ => ZFSet.mem_powerset.trans ZFSet.subset_def⟩,
    ?_,?_,standard_choice,?_,?_,?_⟩
  · exact ⟨ZFSet.omega,⟨∅,ZFSet.omega_zero,ZFSet.notMem_empty⟩,
      fun x h => ⟨insert x x,ZFSet.omega_succ h,fun _ => ZFSet.mem_insert_iff.trans or_comm⟩⟩
  · intro x k
    exact ZFSet.mem_wf.has_min {z | z ∈ x} k
  · intro φ v A
    exact ⟨ZFSet.sep (unary φ v) A,fun _ => ZFSet.mem_sep⟩
  · intro φ v A k
    choose f h using fun x : A => k x x.property
    exact ⟨ZFSet.range f,fun x m =>
      ⟨f ⟨x,m⟩,ZFSet.mem_range.mpr ⟨⟨x,m⟩,rfl⟩,h ⟨x,m⟩⟩⟩
  · intro φ v A k
    choose f h using fun x : A => (k x x.property).exists
    refine ⟨ZFSet.range f,fun y => ⟨?_,?_⟩⟩
    · intro t
      obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp t
      exact ⟨_,x.property,h x⟩
    · rintro ⟨x,m,u⟩
      exact ZFSet.mem_range.mpr ⟨⟨x,m⟩,(k x m).unique (h ⟨x,m⟩) u⟩

/-- An affirmative standard model under the meta-level GCH of exactly
the universe where the type-theoretic question is being asked. -/
theorem standard_positive (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) :
    ZFC ZFSet.{u} ∧ Assertion ZFSet.{u} := by
  refine ⟨standard_zfc,alignment.mpr ?_⟩
  intro I _ _ _
  exact Toronto.discrete_of_GCH I gch

/-- At u=1 the two domains have the same Lean universe level. -/
theorem two_models_under_gch (gch : ∀ c : Cardinal.{1}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) :
    (∃ M : Type 2, ∃ _ : Membership M M, ZFC M ∧ Assertion M) ∧
    (∃ M : Type 2, ∃ _ : Membership M M, ZFC M ∧ ¬ Assertion M) :=
  ⟨⟨ZFSet.{1},inferInstance,standard_positive gch⟩,toronto_countermodel⟩

end Sets
