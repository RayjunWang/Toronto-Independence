import TorontoIndependence.Topology.TorontoFinal
import TorontoIndependence.Topology.TorontoThinning
open Set Function Cardinal TorontoRanks TorontoThinning
open scoped Ordinal
universe u v

/-!
# Name counting and allocation for the fixed product

The names below code countable rows of conditions by optional entries.
The combinatorial statements are in the ground model. The existence of
a generic extension and the forcing theorem are not formalized here.
-/
namespace TorontoNames
open scoped Ordinal

theorem card_index : #Rk = ℵ_ 1 := by
  simp [Rk,mk_Iio_ordinal]

theorem index_infinite : ℵ₀ ≤ #Rk := card_index.symm ▸ aleph0_le_aleph 1

abbrev Rows (P : Type 1) := Rk → ℕ → Option P

def Occurs {P : Type 1} (n : Rows P) (a : Rk) (p : P) :=
  ∃ k, n a k = some p

theorem encode {P : Type 1} (A : Rk → Set P) (ct : ∀ a, (A a).Countable) :
    ∃ n : Rows P, ∀ a p, Occurs n a p ↔ p ∈ A a := by
  classical
  have rows : ∀ a, ∃ f : ℕ → Option P, ∀ p, (∃ k, f k = some p) ↔ p ∈ A a := by
    intro a
    by_cases ne : (A a).Nonempty
    · obtain ⟨g,hg⟩ := (ct a).exists_eq_range ne
      refine ⟨fun k => some (g k),?_⟩
      intro p
      simp [hg]
    · exact ⟨fun _ => none,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
  choose n hn using rows
  exact ⟨n,hn⟩

variable {I P : Type 1} [LinearOrder I] [Nonempty I]

structure Size (I P : Type 1) [LinearOrder I] : Prop where
  infinite : ℵ₀ ≤ #I
  power : #I ^ #Rk = #I
  cond : #P ≤ #I
  initial : ∀ i : I, #↥(Iic i) < #I

omit [Nonempty I] in
theorem Size.names (sz : Size I P) : #(Rows P) ≤ #I := by
  have h : #(Option P) ≤ #I := by
    rw [mk_option,← add_one_eq sz.infinite]
    exact add_le_add_left sz.cond _
  have h1 : #(ℕ → Option P) ≤ #I := by
    simp only [mk_arrow,mk_nat,lift_aleph0,lift_uzero]
    calc
      _ ≤ #I ^ ℵ₀ := power_le_power_right h
      _ ≤ #I ^ #Rk := power_le_power_left (aleph0_pos.trans_le sz.infinite).ne' index_infinite
      _ = _ := sz.power
  rw [Rows,mk_arrow,lift_id,lift_id]
  exact (power_le_power_right h1).trans_eq sz.power


/-- No family of at most aleph-one indices is cofinal. The proof is
the diagonal argument directly from the power assumption. -/
theorem Size.bound (sz : Size I P) {A : Type 1} (ha : #A ≤ #Rk) (x : A → I) :
    ∃ i, ∀ a, x a < i := by
  classical
  have le : #(A → I) ≤ #I := by
    rw [mk_arrow,lift_id,lift_id]
    exact (power_le_power_left (aleph0_pos.trans_le sz.infinite).ne' ha).trans_eq sz.power
  obtain ⟨f⟩ := (le_def _ _).mp le
  let e : I → A → I := invFun f
  have surj : Surjective e := invFun_surjective f.injective
  have bad : ∀ a, ∃ v : I, ∀ j ≤ x a, e j a ≠ v := by
    intro a
    by_contra! yes
    have onto : Surjective (fun j : Iic (x a) => e j a) := by
      intro v
      obtain ⟨j,lt,eq⟩ := yes v
      exact ⟨⟨j,lt⟩,eq⟩
    exact (sz.initial _).not_ge (mk_le_of_surjective onto)
  choose g hg using bad
  obtain ⟨i,hi⟩ := surj g
  exact ⟨i,fun a => lt_of_not_ge fun he => hg a _ he (congrFun hi _)⟩

def Ready (supp : P → Set I) (n : Rows P) (i : I) :=
  ∀ a p, Occurs n a p → ∀ j ∈ supp p, j < i

omit [Nonempty I] in
theorem Ready.mono {supp : P → Set I} {n : Rows P} {i k : I}
    (h : Ready supp n i) (le : i ≤ k) : Ready supp n k :=
  fun a p he j hj => (h a p he j hj).trans_le le

theorem Size.bounded_support (sz : Size I P) {supp : P → Set I}
    (fin : ∀ p, (supp p).Finite) (n : Rows P) :
    ∃ i, Ready supp n i := by
  have size : #(Rk × ℕ) ≤ #Rk := by
    simp only [mk_prod,mk_nat,lift_aleph0,lift_uzero]
    exact mul_le_of_le index_infinite le_rfl index_infinite
  choose b hb using (fun p => (fin p).exists_le)
  let u : I := Classical.arbitrary _
  let high := fun t : Rk × ℕ => (n t.1 t.2).elim u b
  obtain ⟨i,hi⟩ := sz.bound size high
  refine ⟨i,?_⟩
  rintro a p ⟨k,hk⟩ j hj
  have h : high (a,k) < i := hi _
  simp [high,hk] at h
  exact (hb _ _ hj).trans_lt h

omit [Nonempty I] in
theorem Size.cofinal_schedule (sz : Size I P) :
    ∃ schedule : I → Rows P, ∀ n i, ∃ j > i, schedule j = n := by
  classical
  have le : #(Rows P × I) ≤ #I := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_le_of_le sz.infinite sz.names le_rfl
  obtain ⟨f⟩ := (le_def _ _).mp le
  let code := fun j => if h : j ∈ range f then (Classical.choose h).1 else
    (fun _ _ => none : Rows P)
  refine ⟨code,?_⟩
  intro n i
  have ex : ∃ t, i < f (n,t) := by
    by_contra! early
    let h : I → Iic i := fun t => ⟨f (n,t),early _⟩
    have inj : Injective h := fun _ _ eq =>
      (Prod.mk.inj (f.injective (congrArg (Subtype.val : Iic i → I) eq))).2
    exact (sz.initial _).not_ge (mk_le_of_injective inj)
  obtain ⟨t,ht⟩ := ex
  refine ⟨_,ht,?_⟩
  dsimp only [code]
  rw [dif_pos (mem_range_self _)]
  exact congrArg Prod.fst (f.injective (Classical.choose_spec (mem_range_self _)))


def value (G : Set P) (n : Rows P) : Set Rk :=
  {a | ∃ p ∈ G, Occurs n a p}

def stageValue (G : Set P) (supp : P → Set I) (schedule : I → Rows P) (i : I) : Set Rk :=
  value {p ∈ G | ∀ j ∈ supp p, j < i} (schedule i)

omit [Nonempty I] in
theorem stage_eq {supp : P → Set I} {schedule : I → Rows P}
    (i : I) (ready : Ready supp (schedule i) i) (G : Set P) :
    stageValue G supp schedule i = value G (schedule i) := by
  ext a
  exact ⟨fun ⟨p,hp,occ⟩ => ⟨p,hp.1,occ⟩, fun ⟨p,hp,occ⟩ =>
    ⟨p,⟨hp,ready a p occ⟩,occ⟩⟩

/-- In the ground model build one schedule. The stage witnessing the
evaluation equality for a particular ground name is independent of the
filter. In an extension use this with the ground names, without assuming
that the same function enumerates new names. -/
theorem Size.allocate (sz : Size I P) {supp : P → Set I} (fin : ∀ p, (supp p).Finite) :
    ∃ schedule : I → Rows P, ∀ n : Rows P, ∃ i,
      schedule i = n ∧ Ready supp n i ∧
      ∀ G, stageValue G supp schedule i = value G n := by
  obtain ⟨f,hf⟩ := sz.cofinal_schedule
  refine ⟨f,?_⟩
  intro n
  obtain ⟨i,hi⟩ := sz.bounded_support fin n
  obtain ⟨j,hj,eq⟩ := hf n i
  have ok := hi.mono hj.le
  exact ⟨j,eq,ok,fun G => (stage_eq j (by rw [eq]; exact ok) G).trans (congrArg _ eq)⟩

end TorontoNames
