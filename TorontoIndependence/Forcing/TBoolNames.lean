import TorontoIndependence.Forcing.TMatrix

/-!
# Arbitrary Boolean-valued subsets

Use every condition below the membership value as a positive
condition. A thinning gives a listing with precisely the same
Boolean values. Unboundedness in the algebra yields the cone
condition used in the construction.
-/
open Set Function TorontoRanks
namespace TT
universe u
variable {I : Type 1} {B : Type u} [CompleteBooleanAlgebra B] {e : Q I → B}
variable {A : Listing I} {Y : Rk → B} {p : Q I}

def Records (e : Q I → B) (A : Listing I) (Y : Rk → B) :=
  ∀ a, event e (Yes A a) = Y a

theorem Completion.list (h : Completion e) (Y : Rk → B) : ∃ A, Records e A Y := by
  let U : RowsAny I := fun a => {p | e p ≤ Y a}
  obtain ⟨A,red⟩ := nice U
  have up : ∀ a, ∀ p, Yes A a p → e p ≤ Y a := by
    intro a p hit
    apply h.localize
    intro q pq
    obtain ⟨r,qr,z⟩ := red a q
    rcases z with ⟨⟨u,ur,m⟩,_⟩|⟨_,k⟩
    · exact ⟨r,qr,(h.stronger ur).trans m⟩
    · exact (k _ le_rfl (hit.mono (pq.trans qr))).elim
  refine ⟨A,fun a => le_antisymm (iSup_le fun p => up a p.val p.property) ?_⟩
  apply h.test
  intro p le
  apply h.localize
  intro q pq
  obtain ⟨r,qr,z⟩ := red a q
  rcases z with ⟨_,k⟩|⟨no,_⟩
  · exact ⟨r,qr,event_of (D := Yes A a) k⟩
  · exact (no _ le_rfl ⟨p,pq.trans qr,le⟩).elim

theorem Records.yes (l : Records e A Y) (h : Completion e) {a : Rk} (hy : e p ≤ Y a) :
    ∀ q ≥ p, ∃ r ≥ q, Yes A a r := by
  rw [← l a] at hy
  exact h.refine_event (fun _ _ m k => k.mono m) hy

theorem Records.mem (l : Records e A Y) {a : Rk} (hy : Yes A a p) : e p ≤ Y a :=
  (Completion.event_of (D := Yes A a) hy).trans_eq (l a)

theorem Records.unbounded (l : Records e A Y) (h : Completion e) (big : e p ≤ high Y) :
    UnboundedAt A p := by
  intro q pq b
  have le : e p ≤ ⨆ a : Ioi b, Y a.val := big.trans (iInf_le _ b)
  obtain ⟨r,qr,a,yes⟩ := h.join.mp le q pq
  obtain ⟨s,rs,y⟩ := l.yes h yes r le_rfl
  exact ⟨a,a.property,s,qr.trans rs,y⟩

variable {g : Move I}

theorem Represents.total (rep : Represents A g) (l : Records e A Y) (h : Completion e)
    (a : Rk) : high Y ≤ ⨆ b, graph e g a b := by
  apply h.test
  intro p big
  apply h.join.mpr
  intro q pq
  obtain ⟨r,qr,b,_,k⟩ := rep.forward p (l.unbounded h big) q pq a
  exact ⟨r,qr,b,Completion.event_of (D := fun u =>
    Holds u (fun s => g s (Pt.root a)) (Pt.root b)) k⟩

theorem Represents.onto (rep : Represents A g) (l : Records e A Y) (h : Completion e)
    (b : Rk) : high Y ⊓ Y b = high Y ⊓ (⨆ a, graph e g a b) := by
  apply le_antisymm
  · refine le_inf inf_le_left (h.test ?_)
    intro p m
    have big := l.unbounded h (m.trans inf_le_left)
    apply h.join.mpr
    intro q pq
    obtain ⟨r,qr,k⟩ := l.yes h (m.trans inf_le_right) q pq
    obtain ⟨s,rs,a,hit⟩ := rep.backward _ big r (pq.trans qr) b k
    refine ⟨s,qr.trans rs,a,Completion.event_of (D := fun u =>
      Holds u (fun v => g v (Pt.root a)) (Pt.root b)) ?_⟩
    exact fun v sv => (Equiv.eq_symm_apply _).mp (hit v sv).symm
  · refine le_inf inf_le_left (h.test ?_)
    intro p m
    have big := l.unbounded h (m.trans inf_le_left)
    apply h.localize
    intro q pq
    obtain ⟨r,qr,a,k⟩ := h.join.mp (m.trans inf_le_right) q pq
    obtain ⟨s,rs,actual⟩ := h.refine_graph k r le_rfl
    obtain ⟨t,st,b',hit,fwd⟩ := rep.forward _ big s (pq.trans (qr.trans rs)) a
    have eq : b = b' := Pt.root_inj ((actual t st).symm.trans fwd.now)
    exact ⟨t,qr.trans (rs.trans st),l.mem (eq.symm ▸ hit)⟩

end TT
