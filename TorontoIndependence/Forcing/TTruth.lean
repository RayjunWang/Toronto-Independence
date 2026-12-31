import TorontoIndependence.Forcing.TTransfer

/-!
# The Boolean theorem for ordinary Cohen forcing

The statement of BooleanPattern is independent of the poset used in
the construction. It uses only complete Boolean operations, the first
uncountable ordinal, and quantification over matrices and sets. The
graph and comparison inequalities apply to arbitrary Boolean names.
-/
open Set Function Cardinal TorontoRanks TorontoNames TT.Tree Toronto
namespace TT
universe u

/-- Standard Cohen conditions are finite partial binary functions.
Q and its permutations do not occur in the conclusion. -/
theorem any_cohen {K : Type 1} (hi : ℵ₀ ≤ #K) (pow : #K ^ #Rk = #K)
    {B : Type u} [CompleteBooleanAlgebra B] {d : Bits (K × ℕ) → B}
    (h : Completion d) :
    Nontrivial B ∧ PreservesFirstUncountable B ∧
      ∃ J : Type 1, ∃ M : Rk → J → B, BooleanPattern M := by
  obtain ⟨I,sz,F,good⟩ := at_cardinal _ hi pow
  have hr : #Rk ≤ #K := (cantor' _ (one_lt_aleph0.trans_le hi)).le.trans_eq pow
  have iso := cohen (hi.trans_eq sz.symm) (hr.trans_eq sz.symm)
  obtain ⟨f⟩ := Cardinal.eq.mp sz
  have same := iso.change (reindex (Equiv.prodCongr f (Equiv.refl ℕ)))
  obtain ⟨e,k⟩ := h.transfer (Completion.dense_symm same)
  exact ⟨h.nontrivial,k.preserves,F,column e F,good.boolean k⟩

/-- No assumptions on the continuum function or on the existence
of a completion. Use one Cohen real per ground subset of omega-one. -/
theorem boolean_counterexample :
    ∃ B : Type 1, ∃ _ : CompleteBooleanAlgebra B,
      (∃ e : Bits (Set Rk × ℕ) → B, Completion e) ∧ Nontrivial B ∧
      PreservesFirstUncountable B ∧ ∃ J : Type 1, ∃ M : Rk → J → B, BooleanPattern M := by
  obtain ⟨B,str,e,h⟩ := Completion.canonical (Bits (Set Rk × ℕ))
  have hi : ℵ₀ ≤ #(Set Rk) := by
    rw [mk_set]
    exact index_infinite.trans (cantor _).le
  have pow : #(Set Rk) ^ #Rk = #(Set Rk) := by
    rw [mk_set,← power_mul,mul_eq_self index_infinite]
  exact ⟨B,str,⟨e,h⟩,any_cohen hi pow h⟩

/-- Ordinary two-valued instance of the displayed inequalities. -/
theorem two_values {J : Type 1} {M : Rk → J → Prop} (h : BooleanPattern M) :
    ¬ Assertion := by
  obtain ⟨t,s,⟨c⟩,nd,_⟩ := h.topology
  exact fun a => nd (@a Rk t s c)

end TT
