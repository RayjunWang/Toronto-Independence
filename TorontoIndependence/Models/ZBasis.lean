import TorontoIndependence.Models.ZCells

/-!
# The basis axioms hold for arbitrary internal points and cells
-/
namespace BV.Space
open Name TorontoRanks TT Sets
noncomputable section
variable {B J : Type 1} [CompleteBooleanAlgebra B]
variable {M : Rk → J → B} {p : B} {x d e : Name B}

theorem covers (h : p ≤ mem x X) (M : Rk → J → B) :
    p ≤ bex (base M) (fun d => mem x d) := by
  apply points h
  intro a q _ k
  exact bexI (cell M a ∅) (basis_cell _ _ _ q) (move (sym k) (centre _ _ _ _))

def refines (M : Rk → J → B) (d e x : Name B) :=
  bex (base M) fun c => mem x c ⊓ (linked c d ⊓ linked c e)

theorem refiner (hd : p ≤ mem d (base M)) (he : p ≤ mem e (base M))
    (u : p ≤ mem x d) (v : p ≤ mem x e) : p ≤ refines M d e x := by
  classical
  apply points (linkedE (cell_sub hd) u)
  intro a q l k
  apply cells (l.trans hd)
  intro b S r m g
  apply cells ((m.trans l).trans he)
  intro c T w n f
  have wl := (n.trans m).trans l
  have wa := (n.trans m).trans k
  apply bexI (cell M a (S ∪ T)) (basis_cell _ _ _ w)
  refine le_inf (move (sym wa) (centre _ _ _ _)) (le_inf ?_ ?_)
  · exact recenter (n.trans g) (move wa (wl.trans u)) Finset.subset_union_left
  · exact recenter f (move wa (wl.trans v)) Finset.subset_union_right

theorem basis (U : Ultra B) (M : Rk → J → B) : Basis (U.read X) (U.read (base M)) := by
  constructor
  · intro z m
    obtain ⟨d,rfl⟩ := U.rep z
    exact U.linked_iff.mp (U.up (cell_sub le_rfl) (U.belongs.mp m))
  · intro z m
    obtain ⟨x,rfl⟩ := U.rep z
    have h := U.up (covers le_rfl M) (U.belongs.mp m)
    obtain ⟨d,h1,h2⟩ := (U.bex_iff (Cong.mem (.const x) .id)).mp h
    exact ⟨_,h1,h2⟩
  · intro a b z t u i j
    obtain ⟨d,rfl⟩ := U.rep a
    obtain ⟨e,rfl⟩ := U.rep b
    obtain ⟨x,rfl⟩ := U.rep z
    have h : U.yes (refines M d e x) :=
      U.rule (U.meet (U.belongs.mp t) (U.belongs.mp u))
        (U.meet (U.belongs.mp i) (U.belongs.mp j)) fun _ k l =>
          refiner (k.trans inf_le_left) (k.trans inf_le_right)
            (l.trans inf_le_left) (l.trans inf_le_right)
    have P : Cong (fun c => mem x c ⊓ (linked c d ⊓ linked c e)) :=
      (Cong.mem (.const x) .id).inf
        ((Cong.linked .id (.const d)).inf (Cong.linked .id (.const e)))
    obtain ⟨c,m,s⟩ := (U.bex_iff P).mp h
    rw [U.inf,U.inf,U.linked_iff,U.linked_iff] at s
    exact ⟨_,m,s⟩

end
end BV.Space
