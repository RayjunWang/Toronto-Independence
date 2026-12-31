import TorontoIndependence.Forcing.TCertificate

/-!
# Discharging the size hypotheses

Work with the initial ordinal of an arbitrary infinite cardinal with
the indicated power equality. In particular the final theorem has no
hypotheses. Its conclusion is a statement about finite conditions.
-/
open Set Function TorontoRanks TorontoNames TorontoExtension Cardinal
open scoped Ordinal
namespace TT
variable {I : Type 1}

def Pt.graph (x : Pt I) : Set (I × I) := {p | x.lab p.1 = some p.2}

theorem Pt.finite_graph (x : Pt I) : x.graph.Finite := by
  apply Set.Finite.of_injOn (f := Prod.fst) _ _ x.fin
  · rintro ⟨i,j⟩ (h : x.lab i = some j)
    change x.lab i ≠ none
    simp [h]
  · rintro ⟨i,j⟩ (h : x.lab i = some j) ⟨k,l⟩ (g : x.lab k = some l) (e : i = k)
    subst k
    exact Prod.ext rfl (Option.some.inj (h.symm.trans g))

theorem points_le (hi : ℵ₀ ≤ #I) (hr : #Rk ≤ #I) : #(Pt I) ≤ #I := by
  let : Infinite I := aleph0_le_mk_iff.mp hi
  let f : Pt I → Rk × Finset (I × I) := fun x => (x.ord,x.finite_graph.toFinset)
  have inj : Injective f := by
    intro x y e
    have s := congrArg Prod.snd e
    change x.finite_graph.toFinset = y.finite_graph.toFinset at s
    have g : x.graph = y.graph := by
      rw [← x.finite_graph.coe_toFinset,← y.finite_graph.coe_toFinset,s]
    refine Pt.ext (congrArg Prod.fst e) (funext fun i => Option.ext fun j => ?_)
    exact Set.ext_iff.mp g (i,j)
  refine (mk_le_of_injective inj).trans ?_
  simp only [mk_prod,mk_finset_of_infinite,lift_id,mul_eq_self hi]
  exact mul_le_of_le hi hr le_rfl

theorem facts_le (hi : ℵ₀ ≤ #I) (hr : #Rk ≤ #I) : #(Fact I) ≤ #I := by
  have hb : (2 : Cardinal.{1}) ≤ #I := by
    exact le_trans (by simp) hi
  have hp := points_le hi hr
  simp only [Fact,BKey,JKey,Block,Code,mk_sum,mk_prod,mk_bool,mk_option,mk_nat,
    lift_id,lift_uzero,lift_aleph0,lift_ofNat,aleph0_mul_aleph0,add_one_eq hi]
  repeat' first | assumption | rfl | apply mul_le_of_le hi | apply add_le_of_le hi

theorem conditions_le (hi : ℵ₀ ≤ #I) (hr : #Rk ≤ #I) : #(Q I) ≤ #I := by
  let : Infinite Rk := aleph0_le_mk_iff.mp index_infinite
  let f : Rk → Fact I := fun a => .inl (.inl (a,a),false)
  have inj : Injective f := by intro a b e; simpa [f] using e
  let : Infinite (Fact I) := Infinite.of_injective f inj
  let code : Q I → Finset (Fact I) := fun p => p.fin.toFinset
  have e : Injective code := by
    intro p q h
    apply Q.ext
    rw [← p.fin.coe_toFinset,← q.fin.coe_toFinset]
    exact congrArg (fun s : Finset (Fact I) => (s : Set (Fact I))) h
  refine (mk_le_of_injective e).trans ?_
  rw [mk_finset_of_infinite]
  exact facts_le hi hr


/-- The fixed-product result at any infinite fixed point of this exponent. -/
theorem at_cardinal (κ : Cardinal.{1}) (hi : ℵ₀ ≤ κ) (pow : κ ^ #Rk = κ) :
    ∃ I : Type 1, #I = κ ∧ ∃ B : Set (Test I), Certificate B := by
  let I := κ.ord.ToType
  have size : #I = κ := (mk_toType _).trans (card_ord _)
  refine ⟨I,size,?_⟩
  have h : ℵ₀ ≤ #I := hi.trans_eq size.symm
  have hr : #Rk ≤ #I := by
    calc
      _ ≤ κ ^ #Rk := (cantor' _ (one_lt_aleph0.trans_le hi)).le
      _ = #I := pow.trans size.symm
  have init : (#I).ord = typeLT I := by
    rw [size]
    exact (Ordinal.type_toType _).symm
  let : Nonempty I := mk_ne_zero_iff.mp (aleph0_pos.trans_le h).ne'
  have slot : #(I × ℕ) ≤ #I := by
    simp only [mk_prod,mk_nat,lift_aleph0,lift_uzero]
    exact mul_le_of_le h le_rfl h
  obtain ⟨e⟩ := (le_def _ _).mp slot
  obtain ⟨f⟩ := (le_def _ _).mp (points_le h hr)
  exact assemble ⟨e,f⟩ ⟨h,by rw [size,pow],conditions_le h hr,fun i => mk_Iic_lt i init h⟩

/-- Ground theorem, with no hypothesis on cardinal arithmetic. -/
theorem ground :
    ∃ I : Type 1, #I = 2 ^ #Rk ∧ ∃ B : Set (Test I), Certificate B := by
  refine at_cardinal _ (index_infinite.trans (cantor _).le) ?_
  rw [← power_mul,mul_eq_self index_infinite]

end TT
