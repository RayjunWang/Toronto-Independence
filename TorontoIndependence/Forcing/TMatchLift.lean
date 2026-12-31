import TorontoIndependence.Forcing.TWalk

/-!
# Transport under the new permutation

Make the reference trajectories definite. Choose an approximating row
using old words only, then retain the reference matching unchanged as
the initial graph for the simultaneous simulation.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT.Pairing
variable {I : Type 1} {J : Type} {M : Pairing I}
variable {K : Set (Move I)} {m : ℕ} {z : Tuple I J} {E : J → J → Prop} {p q : Q I}

theorem shield (ik : K ⊆ M.T.moves) (base : res M.D p ≤ q)
    (miss : ∀ s ≥ p, ∀ j, ∀ h ∈ words K m, h s (z j) ∉ ends (M.graph q))
    (apart : ∀ s ≥ p, ∀ j k, ¬ E j k → ∀ h ∈ words K m, h s (z j) ≠ z k) :
    Shield K m z E (M.graph q) q := by
  intro s qs j k ne e
  obtain ⟨u,pu,eq,_⟩ := attach (base.trans qs)
  have old : ∀ h ∈ words K m, h s (z j) = h u (z j) := by
    intro h hh
    exact ((M.old.act (words.group M.old.group ik m hh)).moves _).uses.eq eq.symm
  obtain ⟨h,hh,he⟩ := e.initial (by
    intro h hh
    rw [old _ hh]
    exact miss _ pu j h hh)
  exact apart _ pu j k ne h hh ((old _ hh).symm.trans he)

theorem transport (M : Pairing I) : Transports M.S M.D M.T M.S M.next := by
  intro J _ R av z hz E _ p ap q pq A ia fa G ig fg L fl
  rw [show cut M.S ∘ z = z by funext j; exact cut_eq (hz j)] at ap
  obtain ⟨B,ib,fb,K,ik,fk,m,gsub,sub⟩ := M.bounds ia fa ig fg
  obtain ⟨u,qu,f⟩ := prepare ik fk m hz q
  obtain ⟨v,uv,F,g⟩ := guide f.ready ib fb
  have fw := words.fin fk m
  have iw := words.group M.old.group ik m
  obtain ⟨w,vw,Z,fz,miss⟩ := preimages M.old iw fw (ends_fin (M.graph_fin v)) v
  have wi := watch_inc M.old ik g.inc m
  have wf := watch_fin fk g.fin m
  obtain ⟨d,hd,r,wr,dr,near,avoid,apart⟩ := ap _ (pq.trans (qu.trans (uv.trans vw)))
    _ wi wf _ iw fw _ (fl.union fz)
  obtain ⟨s,vs,eq,rs⟩ := M.adjust (vw.trans wr)
  have same := g.ok.graph_eq vs eq
  have ds : d.1 ≤ s := le_trans (by rw [(av d hd).1.eq] : d.1 ≤ res M.D d.1)
    ((res_mono M.D dr).trans rs)
  have guard : Shield K m d.2 E (M.graph s) s := by
    apply shield ik rs _ apart
    intro t rt j h hh
    rw [same]
    exact fun hit => avoid j (Or.inr (miss _ (wr.trans rt) _ hh _ hit))
  have st : M.Follows u K F d.2 E m m s := by
    refine ⟨uv.trans vs,g.ok.mono vs eq,guard,?_⟩
    intro b x y e
    rw [same,g.same] at e
    exact ⟨x,y,e,fun _ _ => Cell.refl _ _ _,fun _ _ => Cell.refl _ _ _⟩
  obtain ⟨t,st',all⟩ := simulate ik fk g f (av _ hd).2 vs st
    ((M.old.lower wi near).mono rs)
  refine ⟨d,hd,t,qu.trans (st.le.trans st'),ds.trans st',?_,
    fun j h => avoid j (Or.inl h),?_⟩
  · intro a ta j b hb
    obtain ⟨w,hw,c,hc,rfl⟩ := sub b hb
    exact (all a ta j _ hw).1 _ hc
  · intro a ta j k ne h hh
    exact (all _ ta j _ (gsub hh)).2 k ne

end TT.Pairing
