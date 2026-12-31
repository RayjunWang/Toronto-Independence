import TorontoIndependence.Models.ZPoints

/-!
# Finite tests and the basis of cells
-/
namespace BV.Space
open Name TorontoRanks TT
noncomputable section
variable {B J : Type 1} [CompleteBooleanAlgebra B]
variable {p r s t : B}

theorem coinR (p r : B) : p ≤ coin r r := by
  rw [coin,inf_idem,inf_idem,sup_compl_eq_top]
  exact le_top

theorem coinS (h : p ≤ coin r s) : p ≤ coin s r := by
  rwa [coin,inf_comm s,inf_comm (sᶜ)]

theorem coinT (h : p ≤ coin r s) (k : p ≤ coin s t) : p ≤ coin r t := by
  apply casesOr h
  · intro q l m
    apply casesOr (l.trans k)
    · intro u d n
      exact (le_inf ((d.trans m).trans inf_le_left) (n.trans inf_le_right)).trans le_sup_left
    · intro u d n
      exact clash ((d.trans m).trans inf_le_right) (n.trans inf_le_left)
  · intro q l m
    apply casesOr (l.trans k)
    · intro u d n
      exact clash (n.trans inf_le_left) ((d.trans m).trans inf_le_right)
    · intro u d n
      exact (le_inf ((d.trans m).trans inf_le_left) (n.trans inf_le_right)).trans le_sup_right

def agree (M : Rk → J → B) (a b : Rk) (S : Finset J) :=
  ⨅ i : S, coin (M a i) (M b i)

def cell (M : Rk → J → B) (a : Rk) (S : Finset J) := row (fun b => agree M b a S)

def base (M : Rk → J → B) :=
  mk (Rk × Finset J) (fun _ => ⊤) (fun i => cell M i.1 i.2)

variable {M : Rk → J → B} {a b c : Rk} {S T : Finset J} {x d : Name B}

theorem agreeI (k : ∀ i ∈ S, p ≤ coin (M a i) (M b i)) : p ≤ agree M a b S :=
  le_iInf fun i => k i i.property

theorem agreeE (h : p ≤ agree M a b S) {i : J} (m : i ∈ S) :
    p ≤ coin (M a i) (M b i) := h.trans (iInf_le _ (⟨i,m⟩ : S))

theorem agreeS (h : p ≤ agree M a b S) : p ≤ agree M b a S :=
  agreeI fun _ k => coinS (agreeE h k)

theorem agreeT (h : p ≤ agree M a b S) (k : p ≤ agree M b c S) : p ≤ agree M a c S :=
  agreeI fun _ m => coinT (agreeE h m) (agreeE k m)

theorem cell_mem (M : Rk → J → B) (a b : Rk) (S : Finset J) :
    mem (pt b) (cell M a S) = agree M b a S := row_mem _ _

theorem centre (M : Rk → J → B) (a : Rk) (S : Finset J) (p : B) :
    p ≤ mem (pt a) (cell M a S) :=
  (agreeI (M := M) (a := a) (b := a) (S := S) (fun _ _ => coinR p _)).trans_eq
    (cell_mem M a a S).symm

theorem basis_cell (M : Rk → J → B) (a : Rk) (S : Finset J) (p : B) :
    p ≤ mem (cell M a S) (base M) := memI (y := base M) (a,S) le_top (eqR _ _)

theorem cells (h : p ≤ mem d (base M))
    (k : ∀ a S, ∀ q ≤ p, q ≤ equal d (cell M a S) → q ≤ t) : p ≤ t :=
  memE h fun i q l _ e => k i.1 i.2 q l e

theorem cell_sub (h : p ≤ mem d (base M)) : p ≤ linked d X := by
  apply cells h
  intro a S q _ e
  exact Cong.linked .id (.const _) (sym e) (row_sub _ q)

theorem smaller (h : p ≤ agree M b a S) (k : S ⊆ T) :
    p ≤ linked (cell M b T) (cell M a S) := by
  apply ballPts (Cong.mem .id (.const _)) (row_sub _ _)
  intro c q l m
  rw [row_mem] at m
  rw [cell_mem]
  exact agreeT (agreeI fun _ n => agreeE m (k n)) (l.trans h)

theorem recenter (e : p ≤ equal d (cell M a S)) (h : p ≤ mem (pt b) d) (k : S ⊆ T) :
    p ≤ linked (cell M b T) d := by
  have m := transport e h
  rw [cell_mem] at m
  exact Cong.linked (.const _) .id (sym e) (smaller m k)

end
end BV.Space
