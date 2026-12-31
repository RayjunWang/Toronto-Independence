import TorontoIndependence.Forcing.TUnion
import TorontoIndependence.Topology.TorontoLimit

/-!
# Countable cuts in the ground product

This is a second proof of the limit step. We work with conditions
attached to each row and select countably many dense rows, including
their projected conditions. No hypothesis of a capture of names or a
preservation theorem for an intermediate universe is needed.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoThinning
open scoped Ordinal
namespace TT
variable {I : Type 1} {J : Type} {S : Set I} {T : Scene I}

def MovingRows (S : Set I) (T : Scene I) (J : Type) :=
  ∀ (p : Rk → Q I) (x : Rk → Tuple I J) (F : Rk → Set (Test I)),
    (∀ a, Over (layers S) (p a)) → (∀ a j, On S (x a j)) →
    (∀ a b, a < b → ∀ i j, x a i ≠ x b j) →
    (∀ a, (F a).Finite) → (∀ a, F a ⊆ T.tests) →
      ∃ a b, a < b ∧ ∃ r, p a ≤ r ∧ p b ≤ r ∧ Close (F b) r (x a) (x b)

theorem local_powers (cl : ∀ t ∈ T.tests, Clopen S (layers S) t)
    (move : ∀ J : Type, [Finite J] → MovingRows S T J) : Powers T := by
  intro J _ p x F fin inc
  let D := layers S
  obtain ⟨f,hf,compat⟩ := knaster (fun a => res Dᶜ (p a))
  let y := fun a j => cut S (x (f a) j)
  obtain ⟨g,hg,R,rows⟩ := thin y (fun v => {v}) countable_singleton
  let h := f ∘ g
  let z := fun a (j : ↥(Rᶜ)) => y (g a) j.val
  obtain ⟨a,b,lt,q,qa,qb,hit⟩ := move _ (fun a => res D (p (h a))) z (F ∘ h)
    (fun _ => res_over _ _) (fun _ _ => on_cut _ _) (fun _ _ l i _ e =>
      i.property (rows.collision l e).1) (fun _ => fin _) (fun _ => inc _)
  obtain ⟨u,au,bu,_⟩ := (compat _ _ (hg lt)).merge
  obtain ⟨r,old,tail⟩ := paste D q u
  have combine : ∀ i, res D (p i) ≤ q → res Dᶜ (p i) ≤ u → p i ≤ r := by
    intro i l k
    apply split_le (D := D)
    · rw [old]
      exact fun _ e => ⟨l e,e.2⟩
    · rw [tail]
      exact fun _ e => ⟨k e,e.2⟩
  refine ⟨_,_,(hf.comp hg) lt,r,combine _ qa au,combine _ qb bu,?_⟩
  intro s rs j t ht
  have c := cl _ (inc (h b) ht)
  rw [← c.crop s,← c.crop s (x (h b) j)]
  by_cases hj : j ∈ R
  · exact congrArg (t s) (rows.same j hj a b)
  obtain ⟨v,qv,e,_⟩ := attach (p := q) (q := s) (D := D)
    (by rw [← old]; exact (res_le _ _).trans rs)
  have eq : ∀ x, t v x = t s x := fun x => (c.reads x).uses.eq e
  rw [← eq,← eq]
  exact hit v qv ⟨j,hj⟩ t ht

theorem closed_index (f : Rk → Rk → Rk) :
    ∃ e : Rk, zero < e ∧ (∀ a < e, ∃ b < e, a < b) ∧
      ∀ i < e, ∀ j < e, f i j < e := by
  let lift := fun a : O => if h : a < ω₁ then (⟨a,h⟩ : Rk) else zero
  let g := fun a b => (f (lift a) (lift b)).val
  obtain ⟨e,pos,small,lim,good⟩ := TorontoLimit.cut (f := g) (fun _ _ _ _ => Subtype.property _)
  let u : Rk := ⟨e,small⟩
  refine ⟨u,pos,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,ab⟩ := lim a ha
    exact ⟨⟨b,hb.trans small⟩,hb,ab⟩
  · intro i hi j hj
    have h := good i hi j hj
    have eq : ∀ a : Rk, lift a = a := fun a => dif_pos (show a.val < ω₁ from a.2)
    dsimp only [g] at h
    rw [eq i,eq j] at h
    exact h

def Allows (N : Set I) (x : Tuple I J) (c : J → J → Prop) :=
  ∀ i j, ¬ c i j → ∃ k ∉ N, (x i).lab k ≠ (x j).lab k

theorem early (x : Rk → Tuple I J) (disj : ∀ a b, a < b → ∀ i j, x a i ≠ x b j)
    {e : Rk} (pos : zero < e)
    {L : Set (Pt I)} (fl : L.Finite) : ∃ i < e, ∀ a > i, a < e → ∀ j, x a j ∉ L := by
  classical
  induction L,fl using Set.Finite.induction_on with
  | empty => exact ⟨_,pos,by simp⟩
  | @insert y L _ _ ih =>
    obtain ⟨i,hi,ok⟩ := ih
    by_cases hit : ∃ a < e, ∃ j, x a j = y
    · obtain ⟨a,ha,j,rfl⟩ := hit
      refine ⟨max i a,max_lt hi ha,?_⟩
      intro b lt be k h
      rcases h with h|h
      · exact disj a b (lt_of_le_of_lt (le_max_right _ _) lt) j k h.symm
      · exact ok b (lt_of_le_of_lt (le_max_left _ _) lt) be k h
    · exact ⟨i,hi,fun a lt ae j h => h.elim
        (fun e' => hit ⟨a,ae,j,e'⟩) (ok a lt ae j)⟩

variable [LinearOrder I] {A : Scene I} {V : I → Scene I}

def AtRows (V : I → Scene I) (stage : Rk → I) (p : Rk → Q I)
    (x : Rk → Tuple I J) (f : Rk → Rk → Rk) :=
  ∀ i j, ∀ c : J → J → Prop, ∀ a > j, Allows (Iic (stage i)) (x a) c →
    ∀ q ≥ res (layers (Iic (stage i))) (p a),
    ∀ F ⊆ (V (stage i)).tests, F.Finite →
      ∃ b, j < b ∧ b < f i j ∧ Allows (Iic (stage i)) (x b) c ∧
        ∃ r ≥ q, res (layers (Iic (stage i))) (p b) ≤ r ∧ Close F r (x b) (x a)

theorem dense_rows [Finite J] (h : History A V S) (stage : Rk → I)
    (mem : ∀ i, stage i ∈ S) (p : Rk → Q I) (x : Rk → Tuple I J) :
    ∃ f, AtRows V stage p x f := by
  classical
  have one : ∀ i j, ∃ k : Rk, ∀ c : J → J → Prop, ∀ a > j,
      Allows (Iic (stage i)) (x a) c →
      ∀ q ≥ res (layers (Iic (stage i))) (p a),
      ∀ F ⊆ (V (stage i)).tests, F.Finite →
        ∃ b, j < b ∧ b < k ∧ Allows (Iic (stage i)) (x b) c ∧
          ∃ r ≥ q, res (layers (Iic (stage i))) (p b) ≤ r ∧ Close F r (x b) (x a) := by
    intro i j
    let P := fun a => res (layers (Iic (stage i))) (p a)
    let U := fun c : J → J → Prop => {a | j < a ∧ Allows (Iic (stage i)) (x a) c}
    choose d sub ct hits using fun c => ((h.good _ (mem i)).hs J).dense P x (U c)
    obtain ⟨k,big⟩ := bound (countable_iUnion ct) id
    refine ⟨k,?_⟩
    intro c a ja ok q aq F inc fin
    obtain ⟨b,hb,r,qr,pb,hit⟩ := hits c a ⟨ja,ok⟩ q aq F inc fin
    exact ⟨b,(sub c hb).1,big _ (mem_iUnion.mpr ⟨c,hb⟩),(sub c hb).2,r,qr,pb,hit⟩
  choose f hf using one
  exact ⟨f,hf⟩

end TT

namespace TT
open Set Function TorontoRanks TT.Q TT.Pt
variable {I : Type 1} {J : Type} {S D : Set (Layer I)} {p q r : Q I}

/-- Glue a projected comparison to one entire earlier row and to an
arbitrary extension of the row at the cut. Outside the projection the
two sets of extra requirements have disjoint supports. -/
theorem glueCut (ds : S ⊆ D) (pd : Over D p) (qs : Over S (res D q))
    (qp : res D q ≤ r) (pp : res S p ≤ r) :
    ∃ u ≥ q, p ≤ u ∧ res S r ≤ u := by
  obtain ⟨v,sv,zv⟩ := paste S r p
  have pv : p ≤ v := by
    apply split_le (D := S)
    · rw [sv]
      exact fun _ h => ⟨pp h,h.2⟩
    · rw [zv]
  have qv : res D q ≤ v := by
    intro a h
    exact res_le S v (a := a) (by
      rw [sv]
      exact ⟨qp h,qs _ h⟩)
  obtain ⟨u,qu,du,_⟩ := attach qv
  have ok : res D v ≤ u := by rw [← du]; exact res_le _ _
  refine ⟨u,qu,fun a h => ok (a := a) ⟨pv h,pd _ h⟩,?_⟩
  rw [← sv]
  exact (res_subset ds v).trans ok

variable [LinearOrder I] {W : Set I} {A : Scene I} {V : I → Scene I}
variable {stage : Rk → I} {e : Rk} {N : Set I}

def segment (stage : Rk → I) (e : Rk) : Set I := {i | ∃ a < e, i ≤ stage a}

theorem down_segment (stage : Rk → I) (e : Rk) : Down (segment stage e) := by
  rintro i ⟨a,ha,hi⟩ j hj
  exact ⟨a,ha,hj.trans hi⟩

theorem segment_sub (h : Down W) (mem : ∀ i, stage i ∈ W) (e : Rk) :
    segment stage e ⊆ W := by
  rintro i ⟨a,_,hi⟩
  exact h (mem a) hi

theorem segment_upto {a : Rk} (ha : a < e) : Iic (stage a) ⊆ segment stage e :=
  fun _ m => ⟨a,ha,m⟩

theorem at_cut (h : History A V W) (mem : ∀ i, stage i ∈ W)
    (pos : zero < e) {F : Set (Test I)} (ff : F.Finite)
    (inc : F ⊆ (joinStages A V (segment stage e)).tests)
    {K : Set (Move I)} (fk : K.Finite) (ik : K ⊆ (joinStages A V (segment stage e)).moves)
    (q : Q I) :
    ∃ i < e, F ⊆ (V (stage i)).tests ∧ K ⊆ (V (stage i)).moves ∧
      Over (layers (Iic (stage i))) (res (layers (segment stage e)) q) := by
  have h' := h.prior (down_segment stage e) (segment_sub h.init mem e)
  obtain ⟨k,⟨i,hi,le⟩,_,a,b,c⟩ := h'.finite (segment_upto (stage := stage) pos le_rfl)
    ff inc fk ik (finite_support _) (over_iff.mp (res_over _ q))
  have ext := h.grow le (mem i)
  exact ⟨i,hi,a.trans ext.1,b.trans ext.2,
    over_iff.mpr fun _ hm => le_trans (c hm) le⟩

def tailEq (N : Set I) (z : Tuple I J) := fun a b => ∀ k ∉ N, (z a).lab k = (z b).lab k

omit [LinearOrder I] in
theorem allowed (sub : W ⊆ N) (z : Tuple I J) : Allows W z (tailEq N z) := by
  intro a b ne
  by_contra! miss
  exact ne (fun k hk => miss k fun h => hk (sub h))

def past (p : Rk → Q I) (x : Rk → Tuple I J) (e : Rk) : Set (Sample I J) :=
  (fun a => (p a,x a)) '' Iio e

theorem compare_cut (h : History A V W) (mem : ∀ i, stage i ∈ W)
    {p : Rk → Q I} {x : Rk → Tuple I J} {f : Rk → Rk → Rk}
    (d : AtRows V stage p x f) (disj : ∀ a b, a < b → ∀ i j, x a i ≠ x b j)
    (ph : ∀ a, Over (layers (Iic (stage a))) (p a))
    (pos : zero < e) (closed : ∀ i < e, ∀ j < e, f i j < e) :
    Approx (joinStages A V (segment stage e)) (p e) (past p x e)
      (cut (segment stage e) ∘ x e) (tailEq (segment stage e) (x e)) := by
  intro q pq F inc ff K ik fk L fl
  let N := segment stage e
  obtain ⟨i,hi,f',k',over⟩ := at_cut h mem pos ff inc fk ik q
  obtain ⟨j,hj,avoid⟩ := early x disj pos fl
  have sn : Iic (stage i) ⊆ N := segment_upto hi
  have sub := layers_mono sn
  have le : res (layers (Iic (stage i))) (p e) ≤ res (layers N) q :=
    (res_subset sub _).trans (res_mono _ pq)
  obtain ⟨b,jb,bf,ok,r,qr,pr,hit⟩ := d i j _ e hj (allowed sn _) _ le F f' ff
  have be := bf.trans (closed i hi j hj)
  have bn : Over (layers N) (p b) := (ph b).mono (layers_mono (segment_upto be))
  obtain ⟨u,qu,pu,ru⟩ := glueCut sub bn over qr pr
  refine ⟨(p b,x b),⟨b,be,rfl⟩,u,qu,pu,?_,avoid b jb be,?_⟩
  · have g := h.good _ (mem i)
    have agree := (g.lower f' hit).mono ru
    intro s us a t ht
    have c := (g.cl (f' ht)).mono sn sub
    exact (agree s us a t ht).trans (c.crop s (x e a)).symm
  · intro s _ a l ne m hm eq
    obtain ⟨k,hk,neq⟩ := ok a l ne
    exact neq ((((h.good _ (mem i)).act (k' hm)).acts s).tail (x b a) k hk |>.symm.trans
      (congrArg (fun y => y.lab k) eq))

end TT
