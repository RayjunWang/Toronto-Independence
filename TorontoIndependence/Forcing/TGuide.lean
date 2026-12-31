import TorontoIndependence.Forcing.TPaths

/-!
# Uniform tests near the reference graph

An old finite test set separates all endpoints and ensures the correct
rank inequality near every input of the reference graph, in both
directions. The old layers suffice to decide these requirements.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT.Pairing

variable {I : Type 1} {J : Type} {M : Pairing I} {p q u : Q I}
variable {K : Set (Move I)} {F B : Set (Test I)} {n : ℕ}
variable {z : Tuple I J}

def FixedWords (M : Pairing I) (K : Set (Move I)) (n : ℕ) (z : Tuple I J) (p : Q I) :=
  ∀ j, ∀ w ∈ M.W K n, FixedAt p (fun s => w s (z j))

theorem FixedWords.mono (ok : M.FixedWords K n z p) (pq : p ≤ q) :
    M.FixedWords K n z q :=
  fun j w hw => (ok j w hw).mono pq

theorem fixAll [Finite J] (ik : K ⊆ M.T.moves) (fk : K.Finite) (n : ℕ)
    (z : Tuple I J) (p : Q I) : ∃ q ≥ p, M.FixedWords K n z q := by
  obtain ⟨q,pq,fx⟩ := decideMany (finite_univ.prod (M.Wfin fk n))
    (fun t : J × Move I => fun s => t.2 s (z t.1))
    (fun _ e => ((M.actsW ik fk e.2).moves _).stable) p
  exact ⟨q,pq,fun j w hw => fx (j,w) ⟨mem_univ _,hw⟩⟩

structure Prepared (M : Pairing I) (K : Set (Move I)) (n : ℕ) (z : Tuple I J)
    (p : Q I) : Prop where
  ready : M.Resolved p
  fixed : M.FixedWords K n z p
  jump : ∀ j, ∀ w ∈ M.W K n, ∀ d, ∃ b, Edge (M.graph p) d (w p (z j)) b

theorem prepare [Finite J] (ik : K ⊆ M.T.moves) (fk : K.Finite)
    (n : ℕ) (sz : ∀ j, On M.S (z j)) (p : Q I) :
    ∃ q ≥ p, M.Prepared K n z q := by
  obtain ⟨v,pv,fix⟩ := fixAll ik fk n z p
  let A := (univ : Set J) ×ˢ (M.W K n ×ˢ (univ : Set Bool))
  let P := fun t : J × Move I × Bool => fun u => ∃ b, Edge (M.graph u) t.2.2 (t.2.1 v (z t.1)) b
  have step : ∀ t ∈ A, ∀ u, ∃ r ≥ u, P t r :=
    fun t h u => M.total u _ _ (((M.actsW ik fk h.2.1).acts v).preserves (sz _))
  have mono : ∀ t ∈ A, ∀ u r, u ≤ r → P t u → P t r := by
    rintro t _ u r ur ⟨b,h⟩
    exact ⟨b,h.mono (M.graph_mono ur)⟩
  obtain ⟨u,vu,edges⟩ := finite_step (P := P) (finite_univ.prod ((M.Wfin fk n).prod finite_univ))
    step mono v
  obtain ⟨q,uq,_,rq⟩ := M.resolve u
  refine ⟨q,pv.trans (vu.trans uq),rq,fix.mono (vu.trans uq),?_⟩
  intro j w hw d
  obtain ⟨b,e⟩ := edges (j,w,d) ⟨mem_univ _,hw,mem_univ _⟩
  have eq : w q (z j) = w v (z j) := fix j w hw _ (vu.trans uq)
  rw [eq]
  exact ⟨b,e.mono (M.graph_mono uq)⟩

def High (M : Pairing I) (F : Set (Test I)) (p : Q I) (d : Bool) (a : Pt I) :=
  ∀ x, On M.S x → x ≠ a → ∀ v ≥ p, FixedAt v (M.c d x) →
    Above v (fun s => Cell F s x a) → Below (M.c d x v) (M.c d a v).1

theorem High.mono {d : Bool} {a : Pt I} (h : M.High F p d a) (pq : p ≤ q) :
    M.High F q d a := fun _ sx ne _ qv => h _ sx ne _ (pq.trans qv)

theorem High.res {d : Bool} {a : Pt I} (h : M.High F p d a) (inc : F ⊆ M.T.tests) :
    M.High F (Q.res M.D p) d a := by
  intro x sx ne v pv fx cell
  obtain ⟨s,ps,eq,_⟩ := attach pv
  have vs : Q.res M.D v ≤ s := by rw [← eq]; exact Q.res_le _ _
  have hit := h x sx ne s ps ((((M.blocks d).reads _).uses.lower fx).mono vs)
    (((M.old.obs inc _ _).force cell).mono vs)
  rw [((M.blocks d).reads x).uses.eq eq,((M.blocks d).reads a).uses.eq eq] at hit
  exact hit

theorem high (M : Pairing I) (d : Bool) (a : Pt I) (sa : On M.S a) (p : Q I) :
    ∃ q ≥ p, ∃ F ⊆ M.T.tests, F.Finite ∧ M.High F q d a := by
  obtain ⟨q,pq,fx,F,inc,fin,h⟩ := (M.blocks d).localBound _ sa p
  refine ⟨q,pq,F,inc,fin,?_⟩
  intro x sx neq u qu fix hit
  rw [fx u qu]
  exact h x sx neq _ qu fix hit

structure Guide (M : Pairing I) (p q : Q I) (B : Set (Test I)) (F : Set (Test I)) : Prop where
  le : p ≤ q
  ok : M.Resolved q
  same : M.graph q = M.graph p
  inc : F ⊆ M.T.tests
  fin : F.Finite
  keep : B ⊆ F
  sep : ∀ s ≥ q, ∀ x ∈ ends (M.graph p), ∀ y ∈ ends (M.graph p), Cell F s x y → x = y
  high : ∀ a ∈ ends (M.graph p), ∀ d, M.High F q d a

theorem ends_on (M : Pairing I) (p : Q I) : ∀ x ∈ ends (M.graph p), On M.S x := by
  rintro _ (⟨⟨x,y⟩,e,rfl⟩|⟨⟨x,y⟩,e,rfl⟩)
  · exact (app (d := false) (x := x) (y := y) e).1
  · exact (app (d := false) (x := x) (y := y) e).2.1

theorem guide (ok : M.Resolved p) (ib : B ⊆ M.T.tests) (fb : B.Finite) :
    ∃ q ≥ p, ∃ F, M.Guide p q B F := by
  classical
  let Z := ends (M.graph p)
  have fz : Z.Finite := ends_fin (M.graph_fin _)
  obtain ⟨v,pv,A,ia,fa,sep⟩ := M.old.distinguish fz (M.ends_on _) p
  let P := fun t : Pt I × Bool => fun r => ∃ F ⊆ M.T.tests, F.Finite ∧ M.High F r t.2 t.1
  have mono : ∀ t ∈ Z ×ˢ univ, ∀ r u, r ≤ u → P t r → P t u := by
    rintro t _ r u le ⟨F,inc,fin,h⟩
    exact ⟨F,inc,fin,h.mono le⟩
  obtain ⟨u,vu,all⟩ := finite_step (P := P) (fz.prod finite_univ)
    (fun _ h => M.high _ _ (M.ends_on _ _ h.1)) mono v
  have := (fz.prod (finite_univ (α := Bool))).to_subtype
  choose G ig fg good using (show ∀ t : ↥(Z ×ˢ (univ : Set Bool)), P t u from
    fun t => all _ t.2)
  let F := B ∪ A ∪ ⋃ t, G t
  obtain ⟨q,pq,eq,uq⟩ := M.adjust (pv.trans vu)
  refine ⟨q,pq,F,pq,ok.mono pq eq,ok.graph_eq pq eq,
    union_subset (union_subset ib ia) (iUnion_subset ig),
    (fb.union fa).union (finite_iUnion fg),subset_union_left.trans subset_union_left,?_,?_⟩
  · intro s qs x hx y hy hit
    obtain ⟨r,ur,e,_⟩ := attach (uq.trans qs)
    have hr : Cell A r x y := ((M.old.obs ia x y).eq e).symm ▸
      hit.sub (subset_union_right.trans subset_union_left)
    exact sep _ (vu.trans ur) _ hx _ hy hr
  · intro a ha d x sx ne w qw fw cell
    let t : ↥(Z ×ˢ (univ : Set Bool)) := ⟨(a,d),ha,mem_univ d⟩
    exact (good t).res (ig t) x sx ne w (uq.trans qw) fw
      (fun s ws => (cell s ws).sub ((subset_iUnion G t).trans subset_union_right))

end TT.Pairing
