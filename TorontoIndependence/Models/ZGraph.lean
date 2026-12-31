import TorontoIndependence.Models.ZHigh

/-!
# Reading a Boolean graph as a set of Kuratowski pairs
-/
namespace BV.Space
open Name TorontoRanks TT Sets
noncomputable section
variable {B J : Type 1} [CompleteBooleanAlgebra B]
variable {M : Rk → J → B} {H : Rk → Rk → B} {p t : B}
variable {y x u v z : Name B}

def graphName (H : Rk → Rk → B) :=
  mk (Rk × Rk) (fun i => H i.1 i.2) (fun i => op (pt i.1) (pt i.2))

theorem graphI (a b : Rk) (h : p ≤ H a b) : p ≤ edge (graphName H) (pt a) (pt b) :=
  memI (y := graphName H) (a,b) h (eqR _ _)

theorem graphE (h : p ≤ edge (graphName H) x y)
    (k : ∀ a b, ∀ q ≤ p, q ≤ H a b → q ≤ equal x (pt a) → q ≤ equal y (pt b) → q ≤ t) :
    p ≤ t := by
  apply memE h
  rintro ⟨a,b⟩ q l w e
  exact k a b q l w (op_fst e) (op_snd e)

theorem graph_at (a b : Rk) :
    edge (graphName H) (pt a) (pt b) = H a b := by
  apply le_antisymm _ (graphI _ _ le_rfl)
  apply graphE le_rfl
  intro c d q _ h e f
  apply same e
  rintro rfl
  apply same f
  rintro rfl
  exact h

theorem no_collision (P : BooleanCopy M (weights z) H)
    (h : p ≤ edge (graphName H) x y) (k : p ≤ edge (graphName H) u v)
    (g : ∀ q ≤ p, (q ≤ equal x u → q ≤ equal y v) →
      (q ≤ equal y v → q ≤ equal x u) → q ≤ t) : p ≤ t := by
  apply graphE h
  intro a b q l w e d
  apply graphE (l.trans k)
  intro c j r m s i o
  by_cases eq : a = c ↔ b = j
  · apply g r (m.trans l)
    · intro xeq
      apply same (chain (sym (m.trans e)) (chain xeq i))
      intro ac
      have := eq.mp ac
      subst j
      exact chain (m.trans d) (sym o)
    · intro yeq
      apply same (chain (sym (m.trans d)) (chain yeq o))
      intro bj
      have := eq.mpr bj
      subst c
      exact chain (m.trans e) (sym i)
  · exact (le_inf (m.trans w) s).trans ((P.unique _ _ _ _ eq).le.trans bot_le)

theorem in_range (P : BooleanCopy M (weights y) H) (b : Rk)
    (l : p ≤ high (weights y)) :
    p ≤ weights y b ↔ p ≤ ⨆ a, H a b := by
  have t := P.onto b
  exact ⟨fun h => ((le_inf l h).trans_eq t).trans inf_le_right,
    fun h => ((le_inf l h).trans_eq t.symm).trans inf_le_right⟩

theorem graph_pairs (P : BooleanCopy M (weights y) H) (l : p ≤ high (weights y))
    (m : p ≤ mem z (graphName H)) :
    p ≤ bex X (fun x => bex y (fun b => equal z (op x b))) := by
  apply memE m
  rintro ⟨a,b⟩ q n w e
  have mb := (in_range P b (n.trans l)).mpr (le_iSup_of_le a w)
  exact bexI (pt a) (point _ _) (bexI (pt b) mb e)

theorem graph_total (P : BooleanCopy M (weights y) H) (l : p ≤ high (weights y))
    (m : p ≤ mem x X) : p ≤ bex y (edge (graphName H) x) := by
  apply points m
  intro a q n e
  apply casesJoin ((n.trans l).trans (P.total a))
  intro b r k w
  have mb := (in_range P b (k.trans (n.trans l))).mpr (le_iSup_of_le a w)
  exact bexI (pt b) mb (shift (sym (k.trans e)) (eqR _ _) (graphI a b w))

theorem graph_onto (P : BooleanCopy M (weights y) H) (l : p ≤ high (weights y))
    (s : p ≤ linked y X) (m : p ≤ mem v y) :
    p ≤ bex X (fun x => edge (graphName H) x v) := by
  apply points (linkedE s m)
  intro b q n e
  apply casesJoin ((in_range P b (n.trans l)).mp (move e (n.trans m)))
  intro a r k w
  exact bexI (pt a) (point _ _) (shift (eqR _ _) (sym (k.trans e)) (graphI a b w))

end
end BV.Space
