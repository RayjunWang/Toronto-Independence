import TorontoIndependence.Models.ZBijection

/-!
# Pulling finite tests across a graph

The same lemma works in the two directions. It also works for mixed
centres and for a basic neighbourhood given by an arbitrary name.
-/
namespace BV.Space
open Name TorontoRanks TT Sets
noncomputable section
variable {B J : Type 1} [CompleteBooleanAlgebra B]
variable {M : Rk → J → B} {R : Name B → Name B → B}
variable {p : B} {x y A C v : Name B}

def Columns (M : Rk → J → B) (R : Name B → Name B → B) :=
  ∀ i, ∃ j, ∀ a b, R (pt a) (pt b) ≤ coin (M b i) (M a j)

theorem finite_tests (h : Columns M R) (S : Finset J) :
    ∃ T : Finset J, ∀ a b c d, ∀ q : B, q ≤ R (pt a) (pt b) →
      q ≤ R (pt c) (pt d) → q ≤ agree M c a T → q ≤ agree M d b S := by
  classical
  choose f hf using h
  refine ⟨S.image f,?_⟩
  intro a b c d q m n t
  apply agreeI
  intro i w
  have k := agreeE t (Finset.mem_image_of_mem f w)
  exact coinT (n.trans (hf i c d)) (coinT k (coinS (m.trans (hf i a b))))

theorem across (r : Cong₂ R) (h : Columns M R) (f : p ≤ linked A X)
    (g : p ≤ linked C X) (a b : Rk) (k : p ≤ R (pt a) (pt b))
    (m : p ≤ mem v (base M)) (n : p ≤ mem (pt b) v) :
    p ≤ preOpen A C (base M) R v (pt a) := by
  apply cells m
  intro j S q l e
  have sub := recenter e (l.trans n) (T := S) (Finset.Subset.refl S)
  obtain ⟨T,ok⟩ := finite_tests h S
  apply bexI (cell M a T) (basis_cell _ _ _ q)
  apply le_inf (centre _ _ _ _)
  apply ballI
  intro x t w mx
  apply ballI
  intro y u d my
  apply impI
  intro z i xy
  apply impI
  intro o bnd xT
  have ot := (bnd.trans i).trans d
  have oq := ot.trans w
  apply points (linkedE ((oq.trans l).trans f) (ot.trans mx))
  intro c jn jl xc
  apply points (linkedE ((jl.trans (oq.trans l)).trans g) ((jl.trans bnd).trans (i.trans my)))
  intro b' wn wl yb
  have xc' := wl.trans xc
  have wo := wl.trans jl
  have wq := wo.trans oq
  have m' := move xc' (wo.trans xT)
  rw [cell_mem] at m'
  have r' := r.snd (pt c) yb (r.fst y xc' ((wo.trans bnd).trans xy))
  have result := ok a b c b' wn ((wq.trans l).trans k) r' m'
  apply move (sym yb)
  apply linkedE (wq.trans sub)
  rw [cell_mem]
  exact result

theorem local_tests (r : Cong₂ R) (h : Columns M R) (f : p ≤ linked A X)
    (g : p ≤ linked C X) : p ≤ ball A (fun x => ball C (localTest A C (base M) R x)) := by
  apply ballPts (Cong.ball (.const C) (lt_left r)) f
  intro a q l _
  apply ballPts (lt_right r (pt a)) (l.trans g)
  intro b t j _
  apply impI
  intro u i k
  apply ballI
  intro v w e m
  apply impI
  intro z d n
  have zu := d.trans e
  have zp := ((zu.trans i).trans j).trans l
  exact across r h (zp.trans f) (zp.trans g) a b (zu.trans k) (d.trans m) n

theorem local_read (U : Ultra B) {F : U.World → U.World → Prop}
    (r : U.represents₂ F R) (h : Columns M R) (f : IsSub (U.read A) (U.read X))
    (g : IsSub (U.read C) (U.read X)) :
    Local (U.read A) (U.read C) (U.read (base M)) F :=
  (U.local_iff r).mp (U.rule (U.linked_iff.mpr f) (U.linked_iff.mpr g)
    fun _ => local_tests r.1 h)

end
end BV.Space
