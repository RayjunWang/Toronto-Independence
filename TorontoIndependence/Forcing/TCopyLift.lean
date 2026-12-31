import TorontoIndependence.Forcing.TFill

/-!
# Transport through the copy step

Equal inputs to fresh colors must have equal target colors. For
positions in one part this follows from separation and the unchanged
new label. Across parts we use the old avoidance clause.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT.Paint

variable {I : Type 1} {J : Type} {S : Set I} {D : Set (Layer I)} {T : Scene I}
variable {i : I} {p q : Q I} {K : Set (Move I)} {F : Set (Test I)}

def diff (K : Set (Move I)) :=
  (fun a : Move I × Move I => thenDo a.1 (inv a.2)) '' (K ×ˢ K)

theorem transport (h : Space S D T) (fresh : i ∉ S) (off : dye i ∉ D) :
    Transports S D T (insert i S) (copy S i T) := by
  intro J _ R av z hz c lift p ap q pq F inc fin G ig fg L fl
  obtain ⟨B,ib,fb,K,ik,fk,N,fn,splitF⟩ := split inc fin
  obtain ⟨v,qv,ready⟩ := prepare h i ik fk fn z q
  obtain ⟨w,vw,U,iu,fu,shr⟩ := shrink h ik fk z v
  obtain ⟨u,wu,Z,fz,avd⟩ := preimages h ik fk ((good i v).fin.image Prod.fst) w
  have diffs : diff K ⊆ T.moves := by
    rintro _ ⟨⟨m,l⟩,⟨hm,hl⟩,rfl⟩
    exact h.group.mul (ik hm) (h.group.rev (ik hl))
  have vu := vw.trans wu
  obtain ⟨d,mem,r,ur,dr,near,avoid,apart⟩ := ap u (pq.trans (qv.trans vu))
    (B ∪ U) (union_subset ib iu) (fb.union fu)
    (G ∪ diff K) (union_subset ig diffs) (fg.union ((fk.prod fk).image _))
    (L ∪ Z) (fl.union fz)
  have vr := vu.trans ur
  have sd := (av _ mem).2
  have sd' : ∀ j, On (insert i S) (d.2 j) := fun j => (sd j).mono (subset_insert _ _)
  have pat : Above r (Pattern K N (colors i v) d.2 z) := by
    intro s rs
    refine ⟨?_,ready s (vr.trans rs),?_⟩
    · intro j k m hm l hl eq
      have same : c j k := by
        by_contra ne
        have pair : thenDo m (inv l) ∈ diff K :=
          mem_image_of_mem _ (show (m,l) ∈ K ×ˢ K from ⟨hm,hl⟩)
        exact apart _ rs j k ne _ (Or.inr pair) ((l s).symm_apply_eq.mpr eq)
      have a := (h.act (ik hm)).acts s
      have b := (h.act (ik hl)).acts s
      apply from_insert ((a.mono (subset_insert _ _)).preserves (hz j))
        ((b.mono (subset_insert _ _)).preserves (hz k)) (S := S)
      · apply shr s (wu.trans (ur.trans rs)) d.2 _ j k m hm l hl (congrArg (cut S) eq)
        intro t u' hu'
        exact (near s rs t u' (Or.inr hu')).trans ((h.cl (iu hu')).crop s (z t))
      · rw [a.tail _ _ fresh,b.tail _ _ fresh]
        exact lift j k same i (mem_insert _ _) fresh
    · intro j m hm n _ b used
      exact (avoid j (Or.inr (avd s (ur.trans rs) m hm _ ⟨_,used,rfl⟩))).elim
  obtain ⟨t,rt,add,colorOK⟩ := fill h off ik fk fn (good i v) sd' hz pat
  have dt : d.1 ≤ t := by
    have all : Over {dye i}ᶜ d.1 := (av _ mem).1.mono (res_excl off)
    exact le_trans (by rw [all.eq] : d.1 ≤ res {dye i}ᶜ d.1) ((res_mono _ dr).trans rt)
  have old : res D r ≤ t := (res_subset (res_excl off) _).trans rt
  refine ⟨d,mem,t,qv.trans (Q.absorb vr rt add),dt,?_,fun j x => avoid j (Or.inl x),?_⟩
  · intro s ts j b hb
    rcases splitF b hb with hb|⟨m,hm,n,hn,rfl⟩
    · have hit := h.lower (union_subset ib iu) near s (old.trans ts) j b (Or.inl hb)
      exact hit.trans ((h.cl (ib hb)).crop _ _)
    · exact colorOK s ts j m hm n hn
  · intro s ts j k ne m hm
    obtain ⟨l,rl,e,_⟩ := attach (old.trans ts)
    have eq : m l (d.2 j) = m s (d.2 j) := ((h.act (ig hm)).moves _).uses.eq e
    exact eq ▸ apart _ rl _ _ ne _ (Or.inl hm)

end TT.Paint
