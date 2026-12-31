import TorontoIndependence.Forcing.TBits
import TorontoIndependence.Forcing.TUnion

/-!
# The topology of the copy step

At each step the first new layer is an independent array of bits.
We use its columns and their translates by all old transformations.
-/

open Set Function TorontoRanks TT.Q TT.Pt
namespace TT

variable {I : Type 1} {J : Type} {S : Set I} {D : Set (Layer I)}
variable {T : Scene I} {i : I} {p q : Q I} {K : Set (Move I)} {B : Set (Test I)}

theorem pull_finite (h : Space S D T) (ik : K ⊆ T.moves) (fk : K.Finite)
    (ib : B ⊆ T.tests) (fb : B.Finite) :
    ∃ F ⊆ T.tests, F.Finite ∧
      ∀ p x y, Cell F p x y → ∀ m ∈ K, Cell B p (m p x) (m p y) := by
  let g := fun w : Move I × Test I => pull w.1 w.2
  refine ⟨g '' (K ×ˢ B),?_,(fk.prod fb).image g,?_⟩
  · rintro _ ⟨⟨m,t⟩,⟨hm,ht⟩,rfl⟩
    exact h.closed (ik hm) (ib ht)
  · intro p x y near m hm t ht
    exact near _ (mem_image_of_mem g (show (m,t) ∈ K ×ˢ B from ⟨hm,ht⟩))

theorem fixMoves (h : Space S D T) (ik : K ⊆ T.moves) (fk : K.Finite)
    {A : Set (Pt I)} (fa : A.Finite) (p : Q I) :
    ∃ q ≥ p, ∀ m ∈ K, ∀ x ∈ A, FixedAt q (fun s => m s x) := by
  obtain ⟨q,le,eq⟩ := decideMany (fk.prod fa) (fun a r => a.1 r a.2)
    (fun _ e => ((h.act (ik e.1)).moves _).stable) p
  exact ⟨q,le,fun m e x hx => eq (m,x) ⟨e,hx⟩⟩

theorem preimages (h : Space S D T) (ik : K ⊆ T.moves) (fk : K.Finite)
    {A : Set (Pt I)} (fa : A.Finite) (p : Q I) :
    ∃ q ≥ p, ∃ Z : Set (Pt I), Z.Finite ∧
      ∀ s ≥ q, ∀ m ∈ K, ∀ x, m s x ∈ A → x ∈ Z := by
  obtain ⟨q,pq,fix⟩ := fixMoves (K := inv '' K) h
    (by rintro _ ⟨m,hm,rfl⟩; exact h.group.rev (ik hm)) (fk.image _) fa p
  refine ⟨q,pq,(fun t : Move I × Pt I => (t.1 q).symm t.2) '' (K ×ˢ A),
    (fk.prod fa).image _,?_⟩
  intro s qs m hm x hit
  refine ⟨(m,m s x),⟨hm,hit⟩,?_⟩
  exact (fix _ (mem_image_of_mem _ hm) _ hit s qs).symm.trans ((m s).symm_apply_apply x)

theorem shrink [Finite J] (h : Space S D T) (ik : K ⊆ T.moves) (fk : K.Finite)
    (z : Tuple I J) (p : Q I) :
    ∃ q ≥ p, ∃ F ⊆ T.tests, F.Finite ∧
      ∀ s ≥ q, ∀ d : Tuple I J, (∀ j, Cell F s (d j) (z j)) →
        ∀ j k, ∀ m ∈ K, ∀ n ∈ K, cut S (m s (d j)) = cut S (n s (d k)) →
          cut S (m s (z j)) = cut S (n s (z k)) := by
  obtain ⟨q,pq,fx⟩ := fixMoves h ik fk (finite_range z) p
  let Z := (fun a : Move I × J => cut S (a.1 q (z a.2))) '' (K ×ˢ univ)
  have fz : Z.Finite := (fk.prod finite_univ).image _
  obtain ⟨v,qv,B,ib,fb,sep⟩ :=
    h.distinguish fz (by rintro _ ⟨y,_,rfl⟩; exact on_cut _ _) q
  obtain ⟨F,inc,fin,near⟩ := pull_finite h ik fk ib fb
  refine ⟨v,pq.trans qv,F,inc,fin,?_⟩
  intro s vs d cell j k m hm n hn eq
  have inZ : ∀ u ∈ K, ∀ a, cut S (u s (z a)) ∈ Z := by
    intro u hu a
    exact ⟨(u,a),⟨hu,mem_univ _⟩,congrArg (cut S) (fx _ hu _ (mem_range_self _) s (qv.trans vs)).symm⟩
  apply sep _ vs _ (inZ m hm j) _ (inZ n hn k)
  intro t ht
  have c := h.cl (ib ht)
  rw [c.crop,c.crop]
  exact (near _ _ _ (cell j) m hm t ht).symm.trans ((c.crop s _).symm.trans
    ((congrArg (t s) eq).trans ((c.crop s _).trans (near _ _ _ (cell k) n hn t ht))))

namespace Paint

noncomputable def pigment (S : Set I) (i : I) (n : ℕ) : Test I :=
  fun p x => table i p (cut (insert i S) x) n
noncomputable def color (S : Set I) (i : I) (h : Move I) (n : ℕ) : Test I :=
  pull h (pigment S i n)
noncomputable def copy (S : Set I) (i : I) (T : Scene I) : Scene I :=
  ⟨{t | t ∈ T.tests ∨ ∃ m ∈ T.moves, ∃ n, t = color S i m n},T.moves⟩

theorem old (S : Set I) (i : I) (T : Scene I) : Ext T (copy S i T) :=
  ⟨fun _ h => Or.inl h,Subset.rfl⟩

theorem split {F : Set (Test I)} (sub : F ⊆ (copy S i T).tests) (fin : F.Finite) :
    ∃ B ⊆ T.tests, B.Finite ∧ ∃ K ⊆ T.moves, K.Finite ∧ ∃ N : Set ℕ, N.Finite ∧
      ∀ t ∈ F, t ∈ B ∨ ∃ h ∈ K, ∃ n ∈ N, t = color S i h n := by
  classical
  let A := {t ∈ F | t ∉ T.tests}
  have fa : A.Finite := fin.sep _
  have := fa.to_subtype
  choose m hm n eq using (show ∀ t : A, ∃ m ∈ T.moves, ∃ n, t.val = color S i m n from
    fun t => (sub t.2.1).resolve_left t.2.2)
  refine ⟨F ∩ T.tests,inter_subset_right,fin.inter_of_left _,range m,
    range_subset_iff.mpr hm,finite_range _,range n,finite_range _,?_⟩
  intro t ht
  by_cases e : t ∈ T.tests
  · exact Or.inl ⟨ht,e⟩
  · let a : A := ⟨t,ht,e⟩
    exact Or.inr ⟨_,mem_range_self a,_,mem_range_self a,eq a⟩

theorem cl (h : Space S D T) {t : Test I} (ht : t ∈ (copy S i T).tests) :
    Clopen (insert i S) (insert (dye i) D) t := by
  rcases ht with oldt|⟨g,hg,n,rfl⟩
  · exact (h.cl oldt).mono (subset_insert _ _) (subset_insert _ _)
  apply Clopen.comp _ ((h.act hg).mono (subset_insert _ _) (subset_insert _ _))
  refine ⟨fun p x => ?_,fun x => bit_name (mem_insert _ _)⟩
  unfold pigment
  rw [cut_cut Subset.rfl]

theorem close_under (h : Space S D T) {u : Move I} {t : Test I}
    (hu : u ∈ (copy S i T).moves) (ht : t ∈ (copy S i T).tests) :
    pull u t ∈ (copy S i T).tests := by
  rcases ht with ht|⟨g,hg,n,rfl⟩
  · exact Or.inl (h.closed hu ht)
  · exact Or.inr ⟨_,h.group.mul hu hg,n,rfl⟩

theorem sep (S : Set I) (i : I) (h : GroupLaws T.moves)
    (x y : Pt I) (hx : On (insert i S) x) (hy : On (insert i S) y) (ne : x ≠ y)
    (p : Q I) :
    ∃ q ≥ p, ∃ t ∈ (copy S i T).tests, Above q (fun v => t v x ≠ t v y) := by
  obtain ⟨n,off⟩ := (Set.infinite_univ (α := ℕ)).exists_notMem_finite
    ((good i p).fin.image (fun a => a.2.1))
  have fresh : ∀ z b, ¬ BitAt (colorKey i z n) p b :=
    fun z b mem => off.2 ⟨(z,n,b),mem,rfl⟩
  let a : Pt I × ℕ × Bool := (x,n,true)
  let b : Pt I × ℕ × Bool := (y,n,false)
  have ok : TorontoCopy.Good (insert a (insert b (colors i p))) := by
    refine ⟨((good _ _).fin.insert _).insert _,?_⟩
    intro z k c d hc hd
    simp only [mem_insert_iff,a,b,Prod.mk.injEq] at hc hd
    by_cases kn : k = n
    · subst k
      have ec : (z,n,c) ∉ colors i p := fresh _ _
      have ed : (z,n,d) ∉ colors i p := fresh _ _
      grind
    · have memc : (z,k,c) ∈ colors i p := by grind
      have memd : (z,k,d) ∈ colors i p := by grind
      exact (good _ _).agree memc memd
  obtain ⟨q,pq,eq,_⟩ := colors_write ok (subset_insert _ _ |>.trans (subset_insert _ _))
  have u : BitAt (colorKey i x n) q true := show a ∈ colors i q from eq.symm ▸ mem_insert a _
  have v : BitAt (colorKey i y n) q false := show b ∈ colors i q from eq.symm ▸ Or.inr (mem_insert b _)
  refine ⟨q,pq,color S i _ n,Or.inr ⟨_,h.one,n,rfl⟩,?_⟩
  intro r qr
  change bit (colorKey i (cut (insert i S) x) n) r ≠ bit (colorKey i (cut (insert i S) y) n) r
  rw [cut_eq hx,cut_eq hy,u.stable _ qr,v.stable _ qr]
  decide

end Paint
end TT
