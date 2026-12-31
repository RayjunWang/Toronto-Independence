import TorontoIndependence.Models.ZSeparate

/-!
# Equinumerous internal subsets have unbounded Boolean support

An internal injection into Y would otherwise give a matrix of
disjoint possibilities with a countable family of rows but no common
countable bound. Lift the whole injectivity sentence before taking
meets. The ultrafilter is not assumed countably complete.
-/
namespace BV.Space
open Name TorontoRanks TorontoHS TT Sets Set
noncomputable section
variable {B : Type 1} [CompleteBooleanAlgebra B]
variable {p : B} {y g : Name B}

theorem unbounded (safe : PreservesFirstUncountable B) (W : Rk → Rk → B) (Y : Rk → B)
    (dis : ∀ b a c, a ≠ c → p ⊓ W a b ⊓ W c b ≤ ⊥)
    (tot : ∀ a, p ≤ ⨆ b, Y b ⊓ W a b) : p ≤ high Y := by
  apply le_iInf
  intro b
  have ct : (Iic b).Countable := by
    rw [← Iio_insert]
    exact (countable_coe_iff.mp (small b)).insert _
  obtain ⟨f,hf⟩ := ct.exists_eq_range ⟨b,self_mem_Iic⟩
  let Z := fun n a => p ⊓ W a (f n)
  have d : ∀ n a c, a ≠ c → Z n a ⊓ Z n c = ⊥ := by
    intro n a c h
    exact le_bot_iff.mp ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
      (dis (f n) a c h))
  obtain ⟨a,k⟩ := safe Z d
  apply casesJoin (tot a)
  intro c q l m
  by_cases bc : b < c
  · exact le_iSup_of_le (⟨c,bc⟩ : Ioi b) (m.trans inf_le_left)
  · have h : c ∈ range f := hf ▸ (show c ∈ Iic b from le_of_not_gt bc)
    obtain ⟨n,rfl⟩ := h
    exact (le_inf l (m.trans inf_le_right)).trans ((k n a le_rfl).le.trans bot_le)

def oneOne (g : Name B) := ⨅ x, ⨅ y, ⨅ z, edge g x z ⇨ edge g y z ⇨ equal x y

def into (g y : Name B) := ball X fun x => bex y (edge g x)

theorem injectB {x y z : Name B} (k : p ≤ oneOne g) (m : p ≤ edge g x z)
    (n : p ≤ edge g y z) : p ≤ equal x y := by
  have h : p ≤ edge g x z ⇨ edge g y z ⇨ equal x y :=
    k.trans ((iInf_le _ x).trans ((iInf_le _ y).trans (iInf_le _ z)))
  exact mp (mp h m) n

theorem high_of_injection (safe : PreservesFirstUncountable B) (s : p ≤ linked y X)
    (k : p ≤ oneOne g) (h : p ≤ into g y) : p ≤ high (weights y) := by
  apply unbounded safe (fun a b => edge g (pt a) (pt b))
  · intro b a c ne
    exact distinct ne (injectB (inf_le_left.trans (inf_le_left.trans k))
      (inf_le_left.trans inf_le_right) inf_le_right)
  · intro a
    exact bexPts (Cong.edge (.const g) (.const (pt a)) .id) s
      (ballE (f := fun x => bex y (edge g x)) h (point a p))

theorem inj_read (U : Ultra B) (h : ∀ x y z, Edge (U.read g) x z → Edge (U.read g) y z → x = y) :
    U.yes (oneOne g) := by
  have a : Cong (fun x => ⨅ y, ⨅ z, edge g x z ⇨ edge g y z ⇨ equal x y) :=
    Cong.iInf fun y => Cong.iInf fun z => (Cong.edge (.const g) .id (.const z)).imp
      ((Cong.const _).imp (Cong.equal .id (.const y)))
  apply (U.all a).mpr
  intro x
  have b : Cong (fun y => ⨅ z, edge g x z ⇨ edge g y z ⇨ equal x y) :=
    Cong.iInf fun z => (Cong.const _).imp ((Cong.edge (.const g) .id (.const z)).imp
      (Cong.equal (.const x) .id))
  apply (U.all b).mpr
  intro y
  have c : Cong (fun z => edge g x z ⇨ edge g y z ⇨ equal x y) :=
    (Cong.edge (.const g) (.const x) .id).imp
      ((Cong.edge (.const g) (.const y) .id).imp (.const _))
  apply (U.all c).mpr
  intro z
  rw [U.imp,U.imp,U.edge_iff,U.edge_iff,← U.eq]
  exact h _ _ _

theorem into_read (U : Ultra B)
    (h : ∀ x, x ∈ U.read X → ∃ z, z ∈ U.read y ∧ Edge (U.read g) x z) :
    U.yes (into g y) := by
  have a : Cong (fun x => bex y (edge g x)) :=
    Cong.bex (.const y) (U.edge_repr g).1.fst
  apply (U.ball_iff a).mpr
  intro x m
  obtain ⟨z,n,t⟩ := h _ m
  obtain ⟨w,rfl⟩ := U.rep z
  exact (U.bex_iff ((U.edge_repr g).1.snd x)).mpr ⟨_,n,U.edge_iff.mpr t⟩

theorem large (U : Ultra B) (safe : PreservesFirstUncountable B)
    (s : IsSub (U.read y) (U.read X)) (same : Equinumerous (U.read X) (U.read y)) :
    U.yes (high (weights y)) := by
  obtain ⟨z,h⟩ := same
  obtain ⟨g,rfl⟩ := U.rep z
  exact U.rule (U.linked_iff.mpr s) (U.meet (inj_read U h.injective) (into_read U h.total))
    fun _ l k => high_of_injection safe l (k.trans inf_le_left) (k.trans inf_le_right)

end
end BV.Space
