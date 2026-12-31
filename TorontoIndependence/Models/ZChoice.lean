import TorontoIndependence.Models.ZSelector

/-!
# Internal choice functions and a model of ZFC
-/
namespace BV
open Sets
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]
namespace Name

def inhabited (x : Name B) := ⨆ y, mem y x

theorem inhabited_cong : Cong (@inhabited B _) :=
  Cong.iSup fun y => Cong.mem (.const y) .id

def choicePair (a t : Name B) :=
  bex a fun x => bex x fun y => equal t (op x y)

theorem selection_good (a : Name B) :
    ∃ w : a.idx → Name B, ball a inhabited ≤ ball (selection a w) (choicePair a) := by
  choose w hw using fun i => maximum (Cong.mem .id (.const (a.sub i)))
  refine ⟨w,?_⟩
  have good : Cong (choicePair a) :=
    Cong.bex (.const a) fun x => Cong.bex (.const x) fun y => Cong.equal .id (.const (op x y))
  apply ballChildren good
  intro i p l h
  have m : p ≤ mem (a.sub i) a := (h.trans inf_le_left).trans (child a i)
  have d := (ballE l m).trans (hw i)
  exact bexI (a.sub i) m (bexI (w i) d (eqR _ _))

end Name
open Name
namespace Ultra
variable (U : Ultra B)

theorem choice_pair {a t : Name B} (h : U.yes (choicePair a t)) :
    ∃ x y, x ∈ U.read a ∧ y ∈ x ∧ Ordered (U.read t) x y := by
  have good : Cong (fun x => bex x fun y => equal t (op x y)) :=
    Cong.bex .id fun y => Cong.equal (.const t) (.op .id (.const y))
  obtain ⟨x,m,v⟩ := (U.bex_iff good).mp h
  obtain ⟨y,n,e⟩ := (U.bex_iff (Cong.equal (.const t) (.op (.const x) .id))).mp v
  exact ⟨_,_,m,n,(U.eq.mpr e).symm ▸ U.ordered x y⟩

theorem choice (A : U.World) (h : ∀ x, x ∈ A → ∃ y, y ∈ x) :
    ∃ g, ChoiceGraph A g := by
  obtain ⟨a,rfl⟩ := U.rep A
  have live : U.yes (ball a inhabited) := by
    apply (U.ball_iff inhabited_cong).mpr
    intro x m
    obtain ⟨z,hz⟩ := h _ m
    obtain ⟨y,rfl⟩ := U.rep z
    exact U.up (le_iSup _ y) (U.belongs.mp hz)
  obtain ⟨w,hw⟩ := selection_good a
  let g := selection a w
  have valid : ∀ t, t ∈ U.read g → ∃ x y, x ∈ U.read a ∧ y ∈ x ∧ Ordered t x y := by
    intro t ht
    obtain ⟨b,rfl⟩ := U.rep t
    exact U.choice_pair (U.rule (U.up hw live) (U.belongs.mp ht) fun _ => ballE)
  refine ⟨U.read g,valid,?_⟩
  intro x m
  obtain ⟨b,rfl⟩ := U.rep x
  have d : U.yes (⨆ y, edge g b y) :=
    U.up (selection_total w le_rfl) (U.belongs.mp m)
  obtain ⟨c,v⟩ := (U.ex (Cong.edge (.const g) (.const b) .id)).mp d
  have k : U.read c ∈ U.read b := by
    obtain ⟨x,y,_,n,u⟩ := valid (U.read (op b c)) (U.belongs.mpr v)
    obtain ⟨z,rfl⟩ := U.rep x
    obtain ⟨t,rfl⟩ := U.rep y
    have e := U.eq.mp (U.uniq_ordered u (U.ordered z t))
    rw [op_eq,U.inf] at e
    rw [U.eq.mpr e.1,U.eq.mpr e.2]
    exact n
  refine ⟨U.read c,k,U.edge_iff.mp v,?_⟩
  intro z u
  obtain ⟨t,rfl⟩ := U.rep z
  exact U.eq.mpr (U.rule (U.edge_iff.mpr u) v fun _ => selection_unique)

/-- With Lean's next universe as metatheory this is an ordinary,
set-sized model. No transitivity or external well-foundedness of its
membership relation is asserted. -/
theorem zfc : ZFC U.World where
  ext := U.world_ext
  empty := ⟨_,U.empty_world⟩
  pair := U.pair_exists
  union := U.union_exists
  power := U.power_exists
  infinity := U.infinity
  regularity := U.regularity
  choice := U.choice
  separation := U.schema_sep
  collection := U.schema_coll
  replacement := U.schema_repl

end Ultra
end
end BV
