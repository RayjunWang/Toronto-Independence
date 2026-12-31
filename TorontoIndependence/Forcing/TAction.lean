import TorontoIndependence.Forcing.TInsert
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Completion of the finite graph

At a single finite condition the completion is arbitrary, but is a
permutation even at undecided inputs. Both directions stabilize on
dense sets. Future labels are always fixed.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT
variable {I : Type 1} {S : Set I}

theorem Acts.join (S : Set I) (u : Pt I ≃ Pt I) (su : Acts S u) (x : Pt I) :
    u x = Pt.join S (u (cut S x)) x := by
  apply from_cut (S := S)
  · rw [cut_join,cut_eq (su.preserves (on_cut _ _)),su.crop]
  · intro i hi
    rw [su.tail _ _ hi,join_out hi]

theorem active_swap {a b : Pt I} (ha : On S a) (hb : On S b) :
    ∃ g : Pt I ≃ Pt I, Acts S g ∧ g a = b ∧
      ∀ x, On S x → x ≠ a → x ≠ b → g x = x := by
  classical
  let f := fun x => Pt.join S (Equiv.swap a b (cut S x)) x
  have stay : ∀ x, On S x → On S (Equiv.swap a b x) := by
    intro x hx
    rw [Equiv.swap_apply_def]
    split
    · exact hb
    · split
      · exact ha
      · exact hx
  have crop : ∀ x, cut S (f x) = Equiv.swap a b (cut S x) := by
    intro x
    rw [show f x = _ from rfl,cut_join,cut_eq (stay _ (on_cut S x))]
  have atS : ∀ x, On S x → f x = Equiv.swap a b x := by
    intro x hx
    apply from_cut (S := S)
    · rw [crop,cut_eq hx,cut_eq (stay x hx)]
    · intro j hj
      exact (join_out hj _ _).trans ((hx j hj).trans (stay _ hx _ hj).symm)
  have invol : Involutive f := by
    intro x
    apply from_cut (S := S)
    · rw [crop,crop,Equiv.swap_apply_self]
    · intro j hj
      exact (join_out hj _ _).trans (join_out hj _ _)
  refine ⟨⟨f,f,invol,invol⟩,⟨fun x => ?_,fun x j hj => join_out hj _ _⟩,
    (atS a ha).trans (Equiv.swap_apply_left a b),?_⟩
  · exact (crop x).trans (atS _ (on_cut _ _)).symm
  · exact fun x hx l r => (atS x hx).trans (Equiv.swap_apply_of_ne_of_ne l r)

def FitsGraph (S : Set I) (P : Reln (Pt I)) (u : Pt I ≃ Pt I) :=
  Acts S u ∧ ∀ x y, (x,y) ∈ P → u x = y

theorem completion {P : Reln (Pt I)} (ok : Valid univ P)
    (live : ∀ x y, (x,y) ∈ P → On S x ∧ On S y) :
    ∃ u, FitsGraph S P u := by
  classical
  have fin := ok.fin
  induction P,fin using Set.Finite.induction_on with
  | empty => exact ⟨_,Acts.id _,by simp⟩
  | @insert e P _ fp ih =>
    rcases e with ⟨x,y⟩
    have sub : P ⊆ insert (x,y) P := subset_insert _ _
    obtain ⟨g,sg,fit⟩ := ih ⟨fp,subset_univ _,fun {_ _ _ _} a b => ok.uniq (a.mono sub) (b.mono sub)⟩
      (fun a b h => live a b (sub h))
    obtain ⟨sx,sy⟩ := live x y (mem_insert _ _)
    obtain ⟨h,sh,eq,off⟩ := active_swap (sg.preserves sx) sy
    refine ⟨_,sg.trans sh,?_⟩
    intro a b he
    rcases he with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact eq
    · change h (g a) = b
      by_cases l : a = x
      · subst a
        have by' : b = y := ok.uniq (b := false) (x := x) (sub e) (mem_insert _ _)
        exact eq.trans by'.symm
      have r : g a ≠ y := by
        intro er
        have by' := (fit a b e).symm.trans er
        subst b
        exact l (ok.uniq (b := true) (x := y) (sub e) (mem_insert _ _))
      exact (off _ (sg.preserves (live _ _ (sub e)).1) (fun v => l (g.injective v)) r).trans
        (fit a b e)

open Classical in
noncomputable def complete (S : Set I) (P : Reln (Pt I)) : Pt I ≃ Pt I :=
  if h : ∃ u, FitsGraph S P u then choose h else Equiv.refl _

namespace Pairing
variable (M : Pairing I) {p q : Q I} {x y : Pt I} {d : Bool}

noncomputable def go (M : Pairing I) : Move I := fun p => complete M.S (M.graph p)
noncomputable def gen (M : Pairing I) (d : Bool) : Move I :=
  if d then inv M.go else M.go
def dom (M : Pairing I) := insert (jump M.i) M.D

theorem fits (p : Q I) : FitsGraph M.S (M.graph p) (M.go p) := by
  have ex := completion (S := M.S) (M.valid p) (fun a b he =>
    ⟨(app (d := false) (x := a) (y := b) he).1,(app (d := false) (x := a) (y := b) he).2.1⟩)
  unfold go complete
  rw [dif_pos ex]
  exact Classical.choose_spec ex

theorem graph_res (p : Q I) : M.graph (res M.dom p) = M.graph p := by
  refine Subset.antisymm (M.graph_mono (res_le _ _)) ?_
  rintro ⟨x,y⟩ ⟨sx,sy,a,b,e,ha,hb⟩
  refine ⟨sx,sy,a,b,?_,(((M.index _).reads _).uses.mono (subset_insert _ _)).restrict ha,
    (((M.index _).reads _).uses.mono (subset_insert _ _)).restrict hb⟩
  rw [raw.restricted (show jump M.i ∈ M.dom from mem_insert _ _)]
  exact e

theorem gen_acts (d : Bool) (p : Q I) : Acts M.S (M.gen d p) := by
  cases d
  · exact (M.fits p).1
  · exact (M.fits p).1.symm

theorem gen_inv (d : Bool) : inv (M.gen d) = M.gen (!d) := by cases d <;> rfl

theorem eval (e : Edge (M.graph p) d x y) : M.gen d p x = y := by
  cases d
  · exact (M.fits p).2 _ _ e
  · exact (M.go p).symm_apply_eq.mpr ((M.fits p).2 _ _ e).symm

theorem acts (d : Bool) : Admissible M.S M.dom (M.gen d) := by
  refine ⟨M.gen_acts d,fun x => ⟨?_,?_⟩⟩
  · intro p
    cases d <;> simp [gen,inv,go,M.graph_res]
  · intro p
    obtain ⟨q,pq,y,e⟩ := M.total p d (cut M.S x) (on_cut _ _)
    refine ⟨q,pq,?_⟩
    intro r qr
    change M.gen d r x = M.gen d q x
    rw [Acts.join _ _ (M.gen_acts d r) x,Acts.join _ _ (M.gen_acts d q) x,
      M.eval e,M.eval (e.mono (M.graph_mono qr))]

/-- The graph relates genuine members precisely to genuine members. -/
theorem targets {a : Rk} (e : Edge (M.graph p) false (root a) y) :
    y = root y.ord ∧ Holds p (M.Y y.ord) true := by
  have all : ∀ q ≥ p, y = root y.ord ∧ M.Y y.ord q = true := by
    intro q pq
    have eq := (same_rank (e.mono (M.graph_mono pq))).1
    have h := ((M.blocks false).actual (root a) q).mpr ⟨rfl,rfl⟩
    rw [eq] at h
    exact ((M.blocks true).actual y q).mp h
  exact ⟨(all _ le_rfl).1,fun q pq => (all q pq).2⟩

theorem sources {a : Rk} (e : Edge (M.graph p) true (root a) y)
    (yes : Holds p (M.Y a) true) : y = root y.ord := by
  have eq := (same_rank e).1
  have h := ((M.blocks true).actual (root a) p).mpr ⟨rfl,yes.now⟩
  rw [eq] at h
  exact (((M.blocks false).actual y p).mp h).1

end Pairing
end TT
