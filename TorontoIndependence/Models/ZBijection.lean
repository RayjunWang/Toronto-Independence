import TorontoIndependence.Models.ZGraph

/-!
# The model sees a bijection, including the graph condition
-/
namespace BV.Space
open Name TorontoRanks TT Sets
noncomputable section
variable {B J : Type 1} [CompleteBooleanAlgebra B]
variable {M : Rk → J → B} {H : Rk → Rk → B} {y : Name B}

theorem bijective (U : Ultra B) (P : BooleanCopy M (weights y) H)
    (s : IsSub (U.read y) (U.read X)) (l : U.yes (high (weights y))) :
    Bijection (U.read X) (U.read y) (U.read (graphName H)) := by
  constructor
  · intro t m
    obtain ⟨z,rfl⟩ := U.rep t
    have v := U.rule l (U.belongs.mp m) fun _ => graph_pairs P
    have good : Cong (fun x => bex y fun b => equal z (op x b)) :=
      Cong.bex (.const y) fun b => Cong.equal (.const z) (.op .id (.const b))
    obtain ⟨x,n,w⟩ := (U.bex_iff good).mp v
    obtain ⟨b,o,k⟩ := (U.bex_iff (Cong.equal (.const z) (.op (.const x) .id))).mp w
    exact ⟨_,_,n,o,(U.eq.mpr k).symm ▸ U.ordered x b⟩
  · intro t m
    obtain ⟨x,rfl⟩ := U.rep t
    have v := U.rule l (U.belongs.mp m) fun _ => graph_total P
    obtain ⟨b,n,w⟩ := (U.bex_iff ((U.edge_repr _).1.snd x)).mp v
    exact ⟨_,n,U.edge_iff.mp w⟩
  · intro t m
    obtain ⟨z,rfl⟩ := U.rep t
    have v := U.rule (U.meet l (U.linked_iff.mpr s)) (U.belongs.mp m)
      fun _ h => graph_onto P (h.trans inf_le_left) (h.trans inf_le_right)
    obtain ⟨a,n,w⟩ := (U.bex_iff ((U.edge_repr _).1.fst z)).mp v
    exact ⟨_,n,U.edge_iff.mp w⟩
  · intro a b c m n
    obtain ⟨x,rfl⟩ := U.rep a
    obtain ⟨z,rfl⟩ := U.rep b
    obtain ⟨w,rfl⟩ := U.rep c
    exact U.eq.mpr (U.rule (U.edge_iff.mpr m) (U.edge_iff.mpr n)
      fun _ i j => no_collision P i j (fun _ _ f _ => f (eqR _ _)))
  · intro a b c m n
    obtain ⟨x,rfl⟩ := U.rep a
    obtain ⟨z,rfl⟩ := U.rep b
    obtain ⟨w,rfl⟩ := U.rep c
    exact U.eq.mpr (U.rule (U.edge_iff.mpr m) (U.edge_iff.mpr n)
      fun _ i j => no_collision P i j (fun _ _ _ f => f (eqR _ _)))

end
end BV.Space
