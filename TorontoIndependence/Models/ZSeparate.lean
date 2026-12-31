import TorontoIndependence.Models.ZBasis

/-!
# Hausdorff separation and a nonisolated point
-/
namespace BV.Space
open Name TorontoRanks TorontoInitial TT Sets
noncomputable section
variable {B J : Type 1} [CompleteBooleanAlgebra B]
variable {M : Rk → J → B} {p : B} {x y d : Name B} {a b : Rk}

theorem separate_cells {i : J} (h : p ≤ (coin (M a i) (M b i))ᶜ) :
    p ≤ disj (cell M a {i}) (cell M b {i}) := by
  apply ballPts (Cong.mem .id (.const _)).neg (cell_sub (basis_cell M a {i} p))
  intro c q l m
  rw [cell_mem] at m
  apply negI
  intro r n t
  rw [cell_mem] at t
  have eq := agreeT (agreeS (n.trans m)) t
  exact clash (agreeE eq (Finset.mem_singleton_self _)) ((n.trans l).trans h)

def apart (M : Rk → J → B) (x y : Name B) :=
  bex (base M) fun u => bex (base M) fun v => mem x u ⊓ (mem y v ⊓ disj u v)

theorem separated (s : BooleanPattern M) (m : p ≤ mem x X) (n : p ≤ mem y X)
    (k : p ≤ (equal x y)ᶜ) : p ≤ apart M x y := by
  apply points m
  intro a q l e
  apply points (l.trans n)
  intro b r f g
  by_cases z : a = b
  · subst b
    exact clash (chain (f.trans e) (sym g)) ((f.trans l).trans k)
  apply casesJoin (le_top.trans (s.separates a b z))
  intro i t h u
  exact bexI (cell M a {i}) (basis_cell _ _ _ _)
    (bexI (cell M b {i}) (basis_cell _ _ _ _)
      (le_inf (move (sym ((h.trans f).trans e)) (centre _ _ _ _))
        (le_inf (move (sym (h.trans g)) (centre _ _ _ _)) (separate_cells u))))

theorem t2 (U : Ultra B) (s : BooleanPattern M) :
    Hausdorff (U.read X) (U.read (base M)) := by
  intro u v hu hv ne
  obtain ⟨x,rfl⟩ := U.rep u
  obtain ⟨y,rfl⟩ := U.rep v
  have good : U.yes (apart M x y) :=
    U.rule (U.meet (U.belongs.mp hu) (U.belongs.mp hv)) (U.neg.mpr (mt U.eq.mpr ne))
      fun _ m k => separated s (m.trans inf_le_left) (m.trans inf_le_right) k
  have A : Cong (fun u => bex (base M) fun v => mem x u ⊓ (mem y v ⊓ disj u v)) :=
    Cong.bex (.const _) fun v => (Cong.mem (.const x) .id).inf
      ((Cong.const _).inf (Cong.ball .id fun z => .const (mem z v)ᶜ))
  obtain ⟨d,m,h⟩ := (U.bex_iff A).mp good
  have C : Cong (fun v => mem x d ⊓ (mem y v ⊓ disj d v)) :=
    (Cong.const _).inf ((Cong.mem (.const y) .id).inf (disj_cong d))
  obtain ⟨e,n,t⟩ := (U.bex_iff C).mp h
  rw [U.inf,U.inf] at t
  refine ⟨_,_,m,n,t.1,t.2.1,?_⟩
  intro z i
  obtain ⟨w,rfl⟩ := U.rep z
  exact U.neg.mp ((U.ball_iff (Cong.mem .id (.const e)).neg).mp t.2.2 w i)

theorem accum (s : BooleanPattern M) (m : p ≤ mem d (base M))
    (h : p ≤ mem (pt firstLimit) d) :
    p ≤ bex d (fun y => (equal y (pt firstLimit))ᶜ) := by
  apply cells m
  intro b S q l e
  have z := recenter e (l.trans h) (T := S) (Finset.Subset.refl S)
  apply casesJoin (le_top.trans (s.accumulates S S.finite_toSet))
  intro i r n a
  apply bexI (pt i.val)
  · apply linkedE (n.trans z)
    rw [cell_mem]
    exact a
  · exact negI fun _ _ t => lt_false i.property t

theorem limit (U : Ultra B) (s : BooleanPattern M) :
    LimitPoint (U.read (base M)) (U.read (pt firstLimit)) := by
  intro z m h
  obtain ⟨d,rfl⟩ := U.rep z
  have good := U.rule (U.belongs.mp m) (U.belongs.mp h) fun _ => accum s
  obtain ⟨y,k,t⟩ := (U.bex_iff (Cong.equal .id (.const (pt firstLimit))).neg).mp good
  exact ⟨_,k,mt U.eq.mp (U.neg.mp t)⟩

end
end BV.Space
