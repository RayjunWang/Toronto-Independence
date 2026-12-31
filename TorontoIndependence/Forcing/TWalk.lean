import TorontoIndependence.Forcing.TFollow

/-!
# One breadth-first pass over the words

All requests at a given depth are filled before proceeding to the next
depth. Hence either orientation of a previously realized edge is always
available at sufficient precision.
-/

open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT

variable {I : Type 1} {J : Type}
variable {K : Set (Move I)} {F B : Set (Test I)}
variable {p q u v : Q I} {n m l : ℕ} {z t : Tuple I J} {c : J → J → Prop}

theorem Path.mono {R U : Reln (Pt I)} {a b : Pt I}
    (e : Path K R p a n b) (sub : R ⊆ U) : Path K U p a n b := by
  induction e with
  | nil => exact .nil
  | stay _ h => exact h.stay
  | letter _ g h => exact h.letter g
  | edge _ g h => exact h.edge (g.mono sub)

namespace Pairing
variable {M : Pairing I}

structure Reached (M : Pairing I) (K : Set (Move I)) (F : Set (Test I))
    (t z : Tuple I J) (l n : ℕ) (u : Q I) : Prop where
  fix : M.FixedWords K l t u
  path : ∀ s ≥ u, ∀ j, ∀ w ∈ M.W K l, Path K (M.graph u) s (t j) l (w s (t j))
  hit : ∀ s ≥ u, ∀ j, ∀ w ∈ M.W K l, Cell (watch K F n) s (w s (t j)) (w s (z j))

theorem Reached.mono (a : M.Reached K F t z l n u) (uv : u ≤ v) :
    M.Reached K F t z l n v :=
  ⟨a.fix.mono uv,fun s e j w hw => (a.path s (uv.trans e) j w hw).mono (M.graph_mono uv),
    fun s e => a.hit s (uv.trans e)⟩

theorem Reached.near (a : M.Reached K F t z l n u) (f : M.Prepared K m z p)
    (pu : p ≤ u) (lm : l ≤ m) {w : Move I} (hw : w ∈ M.W K l) (j : J) :
    Near K F n u (w u (t j)) (w p (z j)) := by
  intro s us
  have ht : w s (t j) = w u (t j) := a.fix j _ hw s us
  have hz : w s (z j) = w p (z j) := f.fixed j _ (words.longer _ lm hw) s (pu.trans us)
  rw [← ht,← hz]
  exact a.hit _ us j w hw

theorem reach_zero (M : Pairing I) (hit : Close (watch K F n) u t z) :
    M.Reached K F t z 0 n u := by
  constructor
  · rintro _ w (rfl : w = unitMove I)
    exact fun _ _ => rfl
  · rintro _ _ _ w (rfl : w = unitMove I)
    exact .nil
  · rintro s us j w (rfl : w = unitMove I)
    exact hit _ us j

def Covered (M : Pairing I) (K : Set (Move I)) (t : Tuple I J) (l : ℕ) (u : Q I) :=
  ∀ j, ∀ w ∈ M.W K l, ∀ d, ∃ y, Edge (M.graph u) d (w u (t j)) y

theorem fillLevel [Finite J] (ik : K ⊆ M.T.moves) (fk : K.Finite)
    (g : M.Guide p q B F) (f : M.Prepared K m z p)
    (st : ∀ j, On M.S (t j)) (lm : l ≤ m)
    (qu : q ≤ u) (h : M.Follows p K F t c m n u)
    (a : M.Reached K F t z l n u) :
    ∃ v ≥ u, M.Follows p K F t c m n v ∧ M.Covered K t l v := by
  classical
  let G := (univ : Set J) ×ˢ (M.W K l ×ˢ (univ : Set Bool))
  let P := fun j : J × Move I × Bool => fun v : Q I =>
    ∃ y, Edge (M.graph v) j.2.2 (j.2.1 u (t j.1)) y
  have aux : ∀ R ⊆ G, R.Finite → ∃ v ≥ u, M.Follows p K F t c m n v ∧ ∀ j ∈ R, P j v := by
    intro R sub fin
    induction R,fin using Set.Finite.induction_on with
    | empty => exact ⟨u,le_rfl,h,by simp⟩
    | @insert r R _ _ ih =>
      rcases r with ⟨j,w,d⟩
      obtain ⟨v,uv,hv,past⟩ := ih (fun _ e => sub (Or.inr e))
      have hw : w ∈ M.W K l := (sub (mem_insert _ _)).2.1
      obtain ⟨b,ab⟩ := f.jump j w (words.longer _ lm hw) d
      have sx := ((M.actsW ik fk hw).acts u).preserves (st j)
      have near := (a.near f h.le lm hw j).mono uv
      obtain ⟨s,vs,hs,y,e⟩ := hv.one g (qu.trans uv) ik fk ab sx near
      refine ⟨s,uv.trans vs,hs,?_⟩
      rintro k (rfl|hk)
      · exact ⟨y,e⟩
      · obtain ⟨x,kx⟩ := past k hk
        exact ⟨x,kx.mono (M.graph_mono vs)⟩
  obtain ⟨v,uv,hv,ok⟩ := aux G Subset.rfl (finite_univ.prod ((M.Wfin fk l).prod finite_univ))
  refine ⟨v,uv,hv,?_⟩
  intro j w hw d
  have eq : w v (t j) = w u (t j) := a.fix j w hw _ uv
  rw [eq]
  exact ok (j,w,d) ⟨mem_univ _,hw,mem_univ _⟩

theorem nextFixed [Finite J] (ik : K ⊆ M.T.moves) (fk : K.Finite)
    (a : M.Reached K F t z l n u) (filled : M.Covered K t l u) :
    ∃ v ≥ u, raw M.i v = raw M.i u ∧ M.FixedWords K (l+1) t v := by
  let Z := (fun r : Move I × J => r.1 u (t r.2)) '' (M.W K l ×ˢ univ)
  have fin : Z.Finite := ((M.Wfin fk _).prod finite_univ).image _
  obtain ⟨s,us,fix⟩ := fixMoves M.old ik fk fin u
  obtain ⟨v,uv,eq,sv⟩ := M.adjust us
  refine ⟨v,uv,eq,?_⟩
  rintro j w (hw|⟨⟨w,h⟩,⟨hw,hh⟩,rfl⟩)
  · exact (a.fix _ _ hw).mono uv
  · have ew : ∀ r ≥ u, w r (t j) = w u (t j) := a.fix _ _ hw
    intro r vr
    change h r (w r (t j)) = h v (w v (t j))
    rw [ew r (uv.trans vr),ew v uv]
    rcases hh with old|⟨d,rfl⟩
    · have mem : w u (t j) ∈ Z := mem_image_of_mem _
        (show (w,j) ∈ M.W K l ×ˢ univ from ⟨hw,mem_univ _⟩)
      exact (((M.old.act (ik old)).moves _).uses.lower (fix h old _ mem)).mono sv r vr
    · obtain ⟨y,e⟩ := filled j w hw d
      exact (M.eval (e.mono (M.graph_mono (uv.trans vr)))).trans
        (M.eval (e.mono (M.graph_mono uv))).symm

theorem proceed (g : M.Guide p q B F) (f : M.Prepared K m z p) (lm : l ≤ m)
    (qu : q ≤ u) (h : M.Follows p K F t c m n u)
    (a : M.Reached K F t z l (n+1) u) (ok : M.Covered K t l u)
    (uv : u ≤ v) (fx : M.FixedWords K (l+1) t v) :
    M.Reached K F t z (l+1) n v := by
  have pathHit : ∀ s ≥ v, ∀ j, ∀ w ∈ M.W K (l+1),
      Path K (M.graph v) s (t j) (l+1) (w s (t j)) ∧
      Cell (watch K F n) s (w s (t j)) (w s (z j)) := by
    rintro s vs j _ (hw|⟨⟨w,k⟩,⟨hw,hk⟩,rfl⟩)
    · rename_i w
      refine ⟨((a.path s (uv.trans vs) _ _ hw).mono (M.graph_mono uv)).stay,?_⟩
      have e := (a.near f h.le lm hw j).down (Nat.le_succ _)
      have et : w s (t j) = w u (t j) := a.fix j w hw s (uv.trans vs)
      have ez : w s (z j) = w p (z j) :=
        f.fixed j w (words.longer _ lm hw) s (h.le.trans (uv.trans vs))
      rw [et,ez]
      exact e _ (uv.trans vs)
    · have pat := (a.path s (uv.trans vs) j w hw).mono (M.graph_mono uv)
      have e := a.near f h.le lm hw j
      have et : w s (t j) = w u (t j) := a.fix j w hw s (uv.trans vs)
      have ez : w s (z j) = w p (z j) :=
        f.fixed j w (words.longer _ lm hw) s (h.le.trans (uv.trans vs))
      change Path K _ s _ _ (k s (w s (t j))) ∧ Cell _ s (k s (w s (t j))) (k s (w s (z j)))
      rw [et,ez]
      rw [et] at pat
      rcases hk with hk|⟨d,rfl⟩
      · exact ⟨pat.letter hk,e.move hk s (uv.trans vs)⟩
      · obtain ⟨y,xy⟩ := ok j w hw d
        obtain ⟨b,ab⟩ := f.jump j w (words.longer _ lm hw) d
        have yb := h.partner g qu ab (e.down (Nat.le_succ _)) xy
        rw [M.eval (xy.mono (M.graph_mono (uv.trans vs))),
          M.eval (ab.mono (M.graph_mono (h.le.trans (uv.trans vs))))]
        exact ⟨pat.edge (xy.mono (M.graph_mono uv)),yb _ (uv.trans vs)⟩
  exact ⟨fx,fun s vs j w hw => (pathHit s vs j w hw).1,
    fun s vs j w hw => (pathHit s vs j w hw).2⟩

end Pairing
end TT

namespace TT.Pairing
theorem Reached.down {I : Type 1} {J : Type} {M : Pairing I} {K : Set (Move I)}
    {F : Set (Test I)} {a b : Tuple I J} {l n : ℕ} {u : Q I}
    (h : M.Reached K F a b l (n+1) u) : M.Reached K F a b l n u := by
  refine ⟨h.fix,h.path,?_⟩
  intro s us j w hw
  apply (h.hit s us j w hw).sub
  rintro _ ⟨⟨m,t⟩,⟨hm,ht⟩,rfl⟩
  exact mem_image_of_mem _ (show (m,t) ∈ words K (n+1) ×ˢ F from ⟨Or.inl hm,ht⟩)

variable {I : Type 1} {J : Type} [Finite J]
variable {M : Pairing I} {p q u : Q I} {K : Set (Move I)} {F B : Set (Test I)}
variable {m : ℕ} {z t : Tuple I J} {c : J → J → Prop}

/-- The same extension realizes all finitely many tests and inequalities. -/
theorem simulate (ik : K ⊆ M.T.moves) (fk : K.Finite)
    (g : M.Guide p q B F) (f : M.Prepared K m z p)
    (st : ∀ j, On M.S (t j)) (qu : q ≤ u) (h : M.Follows p K F t c m m u)
    (hit : Close (watch K F m) u t z) :
    ∃ v ≥ u, ∀ s ≥ v, ∀ j, ∀ w ∈ M.W K m,
      Cell B s (w s (t j)) (w s (z j)) ∧ ∀ k, ¬ c j k → w s (t j) ≠ t k := by
  have aux : ∀ l ≤ m, ∃ r ≥ u, M.Follows p K F t c m (m-l) r ∧ M.Reached K F t z l (m-l) r := by
    intro l lm
    induction l with
    | zero => exact ⟨u,le_rfl,h,M.reach_zero hit⟩
    | succ l ih =>
      obtain ⟨r,ur,state,a⟩ := ih (Nat.le_of_succ_le lm)
      have eq : m - l = m - (l+1) + 1 := by omega
      rw [eq] at state a
      obtain ⟨v,rv,hv,fill⟩ := fillLevel ik fk g f st (Nat.le_of_succ_le lm)
        (qu.trans ur) state.down (a.down)
      obtain ⟨w,vw,eq',fx⟩ := nextFixed ik fk (a.mono rv) fill
      exact ⟨w,ur.trans (rv.trans vw),hv.mono vw eq',proceed g f (Nat.le_of_succ_le lm)
        (qu.trans (ur.trans rv)) hv (a.mono rv) fill vw fx⟩
  obtain ⟨v,uv,state,a⟩ := aux m le_rfl
  refine ⟨v,uv,?_⟩
  intro s vs j w hw
  constructor
  · intro r hr
    exact a.hit s vs j w hw _
      (mem_image_of_mem _ (show (unitMove I,r) ∈ words K (m-m) ×ˢ F from
        ⟨words.one _ _,g.keep hr⟩))
  · intro k ne e
    exact state.shield s vs j k ne (e ▸ a.path _ vs j w hw)
end TT.Pairing
