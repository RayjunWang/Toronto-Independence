import TorontoIndependence.Forcing.TBoolNames

/-!
# Verification of the Boolean matrix inequalities
-/
open Set Function TorontoRanks TorontoInitial TT.Pt
namespace TT
universe u
variable {I : Type 1} {B : Type u} [CompleteBooleanAlgebra B] {e : Q I → B}
variable {F : Set (Test I)}

theorem Certificate.boolean_copy (h : Certificate F) (k : Completion e) (Y : Rk → B) :
    ∃ H, BooleanCopy (column e F) Y H := by
  obtain ⟨A,l⟩ := k.list Y
  obtain ⟨g,auto,rep⟩ := h.all_names A
  refine ⟨graph e g,⟨?_,rep.total l k,rep.onto l k,?_,?_⟩⟩
  · intro a b c d diff
    by_contra ne
    exact diff (k.both_graph ne)
  · intro i
    let j : F := ⟨_,auto.preimages _ i.property⟩
    refine ⟨j,?_⟩
    intro a b
    apply k.test
    intro p le
    apply k.localize
    intro q pq
    obtain ⟨r,qr,hit⟩ := k.refine_graph le q pq
    refine ⟨r,qr,k.same (h.reads _ i.property (root b)) ?_⟩
    exact fun s rs => congrArg (i.val s) (hit s rs).symm
  · intro i
    let j : F := ⟨_,auto.images _ i.property⟩
    refine ⟨j,?_⟩
    intro a b
    apply k.test
    intro p le
    apply k.localize
    intro q pq
    obtain ⟨r,qr,hit⟩ := k.refine_graph le q pq
    refine ⟨r,qr,k.same (h.reads _ i.property (root a)) ?_⟩
    exact fun s rs => congrArg (i.val s) ((Equiv.eq_symm_apply _).mpr (hit s rs))

theorem Certificate.boolean_compare (h : Certificate F) (k : Completion e) :
    BooleanCompares (column e F) := by
  intro n W
  apply k.test
  intro p le
  apply k.localize
  intro q pq
  have choose : ∀ a, ∃ r ≥ q, ∃ y, e r ≤ W a y :=
    fun a => k.join.mp (le.trans (iInf_le _ a)) q pq
  choose r qr y hit using choose
  let T := fun a => (Subtype.val : F → Test I) '' ((y a).2 : Set F)
  have fin : ∀ a, (T a).Finite := fun a => (y a).2.finite_toSet.image _
  have sub : ∀ a, T a ⊆ F := by
    rintro a _ ⟨t,_,rfl⟩
    exact t.property
  obtain ⟨a,c,lt,s,as',cs,eq⟩ := h.powers _ r (fun a => (y a).1) T fin sub
  refine ⟨s,(qr a).trans as',le_iSup_of_le a (le_iSup_of_le (⟨c,lt⟩ : Ioi a)
    (le_iSup_of_le (y a) (le_iSup_of_le (y c) ?_)))⟩
  refine le_inf (le_inf ((k.stronger as').trans (hit a)) ((k.stronger cs).trans (hit c))) ?_
  apply le_iInf
  intro j
  apply le_iInf
  intro i
  apply k.same (h.reads _ i.val.property _)
  exact fun u su => eq u su j _ ⟨i.val,i.property,rfl⟩

theorem Certificate.boolean (h : Certificate F) (k : Completion e) :
    BooleanPattern (column e F) := by
  refine ⟨?_,?_,h.boolean_copy k,h.boolean_compare k⟩
  · intro a b ne
    apply k.test
    intro p _
    apply k.join.mpr
    intro q _
    obtain ⟨r,qr,t,m,z⟩ := h.separates a b ne q
    exact ⟨r,qr,⟨t,m⟩,k.different (h.reads t m _) z⟩
  · intro E fin
    apply k.test
    intro p _
    apply k.join.mpr
    intro q _
    have sub : Subtype.val '' E ⊆ F := by
      rintro _ ⟨t,_,rfl⟩
      exact t.property
    obtain ⟨r,qr,a,lt,_,eq⟩ := h.accumulates _ _ sub (fin.image _) ∅ finite_empty
    refine ⟨r,qr,⟨a,lt⟩,le_iInf fun i => ?_⟩
    exact k.same (h.reads _ i.val.property _) (fun s rs => eq s rs _ ⟨i.val,i.property,rfl⟩)

end TT
