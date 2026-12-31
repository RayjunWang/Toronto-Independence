import TorontoIndependence.Forcing.TBits
import TorontoIndependence.Topology.TorontoInitial

/-!
# The starting space on the countable ordinals

Use the initial factor to determine the entries strictly below the
diagonal. The first limit ordinal is approximated by the finite ordinals.
-/

open Set Function TorontoRanks TT.Q TT.Pt TorontoInitial
namespace TT.Start
variable {I : Type 1}

def entry (a b : Rk) : BKey I := .inl (a,b)

noncomputable def matrix (p : Q I) : Table := fun a b => bit (entry a b) p
noncomputable def col (b : Rk) : Test I := fun p x => test (matrix p) x.ord b
noncomputable def initial (I : Type 1) : Scene I := ⟨range col,{unitMove I}⟩

theorem diagonal (B : Table) (a : Rk) : test B a a = true := by simp [test]

theorem clopen (b : Rk) : Clopen ∅ (layers ∅) (col (I := I) b) := by
  refine ⟨fun _ _ => rfl,fun x => ?_⟩
  by_cases e : x.ord < b
  · have eq : (fun p : Q I => col b p x) = bit (entry x.ord b) :=
      funext fun p => below (matrix p) e
    rw [eq]
    exact bit_name (first_layer _)
  · classical
    have eq : (fun p : Q I => col b p x) = (fun _ => decide (x.ord = b)) := by
      funext p
      simp [col,test,e]
    rw [eq]
    exact Name.const _ _

def Square (p : Q I) (S : Set Rk) := ∀ a b t, BitAt (entry a b) p t → a ∈ S ∧ b ∈ S

theorem cover (p : Q I) (F : Set (Test I)) (ff : F.Finite) (inc : F ⊆ range col)
    {J : Type} [Finite J] (x : Tuple I J) :
    ∃ S : Set Rk, S.Finite ∧ Square p S ∧ F ⊆ col '' S ∧ range (ord ∘ x) ⊆ S := by
  obtain ⟨C,ct,u⟩ := finite_indices ff inc
  let axes : Fact I → Set Rk := fun f => match f with
    | .inl (.inl (a,b),_) => {a,b}
    | _ => ∅
  let G := ⋃ f ∈ p.facts, axes f
  have fin : G.Finite := by
    apply p.fin.biUnion
    rintro (⟨(⟨a,b⟩|t),_⟩|t) _
    · exact (finite_singleton _).insert _
    · exact finite_empty
    · exact finite_empty
  refine ⟨G ∪ (C ∪ range (ord ∘ x)),fin.union (ct.union (finite_range _)),?_,
    u.trans (image_mono (subset_union_left.trans subset_union_right)),
    subset_union_right.trans subset_union_right⟩
  intro a b t h
  have eq : axes (.inl (entry a b,t)) = {a,b} := rfl
  exact ⟨Or.inl (mem_iUnion₂.mpr ⟨_,h,eq.symm ▸ mem_insert _ _⟩),
    Or.inl (mem_iUnion₂.mpr ⟨_,h,eq.symm ▸ (show b ∈ ({a,b} : Set Rk) from Or.inr rfl)⟩)⟩

def sq (a : Rk × Rk) (B : Table) : Fact I := .inl (entry a.1 a.2,B a.1 a.2)

theorem set_square {S : Set Rk} (fs : S.Finite) (B : Table) :
    ∃ q : Q I, Over {none} q ∧ (∀ a ∈ S, ∀ b ∈ S, BitAt (entry a b) q (B a b)) := by
  let F : Set (Fact I) := (fun a => sq a B) '' (S ×ˢ S)
  have valid : ∀ {a}, a ∈ F → ∀ {b}, b ∈ F → Fits a b := by
    rintro _ ⟨⟨x,y⟩,_,rfl⟩ _ ⟨⟨u,v⟩,_,rfl⟩ he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
    rfl
  refine ⟨⟨F,(fs.prod fs).image _,@valid⟩,?_,fun a ha b hb => ⟨(a,b),⟨ha,hb⟩,rfl⟩⟩
  rintro _ ⟨a,_,rfl⟩
  rfl

theorem square_covers {p q : Q I} {S W : Set Rk} {B : Table} (sub : S ⊆ W)
    (h : Square p S) (ok : Agrees S (matrix p) B)
    (all : ∀ a ∈ W, ∀ b ∈ W, BitAt (entry a b) q (B a b)) : res {none} p ≤ q := by
  rintro (⟨(⟨a,b⟩|⟨i,x,n⟩),v⟩|⟨⟨i,c⟩,j,k⟩) ⟨he,hk⟩
  · have v' : BitAt (entry a b) p v := he
    obtain ⟨ha,hb⟩ := h _ _ _ v'
    have eq : B a b = v := (ok _ ha _ hb).trans v'.value
    exact eq ▸ all a (sub ha) b (sub hb)
  · cases (show some (i,false) = none from hk)
  · cases (show some (i,true) = none from hk)

theorem read_square {p q : Q I} {S : Set Rk} {B : Table}
    (all : ∀ a ∈ S, ∀ b ∈ S, BitAt (entry a b) p (B a b)) (pq : p ≤ q) :
    Agrees S B (matrix q) :=
  fun _ ha _ hb => ((all _ ha _ hb).mono pq).value

theorem powers (I : Type 1) : Powers (initial I) := by
  intro J _ p x F fin inc
  choose S fs square cols sub using fun i => cover (p i) _ (fin i) (inc i) (x i)
  obtain ⟨g,up,comp⟩ := Q.knaster p
  obtain ⟨i,j,lt,B,left,right,hit⟩ := comparison
    (fun k => ord ∘ x (g k)) (S ∘ g) (fun _ => fs _) (fun _ => sub _) (fun k => matrix (p (g k)))
  let a := g i
  let b := g j
  obtain ⟨v,_,all⟩ := set_square (I := I) ((fs a).union (fs b)) B
  obtain ⟨u,au,bu,_⟩ := (comp i j lt).merge
  obtain ⟨r,er,tail⟩ := paste {none} v u
  have vr : res {none} v ≤ r := by rw [← er]; exact res_le _ _
  have fill : ∀ c ∈ S a ∪ S b, ∀ d ∈ S a ∪ S b, BitAt (entry c d) r (B c d) :=
    fun c hc d hd => vr (a := .inl (entry c d,B c d)) ⟨all c hc d hd,rfl⟩
  have glue : ∀ k, S k ⊆ S a ∪ S b → Agrees (S k) (matrix (p k)) B → p k ≤ u → p k ≤ r := by
    intro k sm ag le
    apply res_split (square_covers sm (square k) ag fill)
    exact le_trans (res_mono _ le) (by rw [← tail]; exact res_le _ _)
  refine ⟨a,b,up lt,r,glue a subset_union_left left au,glue b subset_union_right right bu,?_⟩
  intro s rs k t ht
  obtain ⟨y,hy,rfl⟩ := cols b ht
  have ok := read_square fill rs
  have ma : (x a k).ord ∈ S a := sub _ (mem_range_self k)
  have mb : (x b k).ord ∈ S b := sub _ (mem_range_self k)
  exact (ok.test_eq (Or.inl ma) (Or.inr hy)).trans ((hit k y hy).trans
    ((right.test_eq mb hy).symm.trans (ok.test_eq (Or.inr mb) (Or.inr hy)).symm))

theorem space (I : Type 1) : Space ∅ (layers ∅) (initial I) := by
  refine ⟨?_,?_,⟨rfl,?_,?_⟩,?_,?_,?_,powers I⟩
  · rintro _ ⟨b,rfl⟩
    exact clopen _
  · rintro u (rfl : u = unitMove I)
    exact .id _ _
  · rintro u (rfl : u = unitMove I)
    rfl
  · rintro u v (rfl : u = unitMove I) (rfl : v = unitMove I)
    rfl
  · rintro u t (rfl : u = unitMove I) ht
    exact ht
  · intro x y hx hy ne p
    have diff : x.ord ≠ y.ord := by
      intro eq
      apply ne
      exact from_cut (S := ∅) (by rw [cut_empty,cut_empty,eq])
        (fun i hi => (hx i hi).trans (hy i hi).symm)
    rcases lt_or_gt_of_ne diff with lt|gt
    · refine ⟨p,le_rfl,col x.ord,mem_range_self _,?_⟩
      intro v _
      simp [col,diagonal,above _ lt]
    · refine ⟨p,le_rfl,col y.ord,mem_range_self _,?_⟩
      intro v _
      simp [col,diagonal,above _ gt]
  · intro a
    refine ⟨col a,mem_range_self _,?_⟩
    intro p x
    constructor
    · intro eq
      unfold col
      rw [eq,diagonal]
    · intro yes
      by_contra! bad
      exact Bool.noConfusion ((above (matrix p) bad).symm.trans yes)

def finiteRoots (I : Type 1) : Set (Sample I Unit) :=
  {d | d.1 = ⊥ ∧ ∃ a < firstLimit, d.2 () = root a}

theorem available (I : Type 1) : Available ∅ (layers ∅) (finiteRoots I) := by
  rintro ⟨p,x⟩ ⟨(he : p = ⊥),a,_,eq⟩
  subst p
  refine ⟨fun _ h => h.elim,?_⟩
  rintro ⟨⟩
  exact eq.symm ▸ on_root _ _

theorem approx (I : Type 1) :
    Approx (initial I) ⊥ (finiteRoots I) (fun _ => root firstLimit) (fun _ _ => True) := by
  intro p _ F inc fin K _ _ L fl
  obtain ⟨S,fs,cover',cols,sub⟩ := cover p _ fin inc (fun _ : Unit => root firstLimit)
  obtain ⟨x,lt,miss,B,ag,hit⟩ := accumulation (matrix p) fs (fl.image ord)
  obtain ⟨v,hv,all⟩ := set_square (I := I) (fs.insert x) B
  obtain ⟨q,pq,e,_⟩ := attach (square_covers (subset_insert _ _) cover' ag all)
  refine ⟨(⊥,fun _ => root x),⟨rfl,x,lt,rfl⟩,q,pq,bot_le,?_,
    fun _ h => miss ⟨_,h,rfl⟩,fun _ _ _ _ ne => (ne trivial).elim⟩
  intro u qu _ t ht
  obtain ⟨b,hb,rfl⟩ := cols ht
  have vr : res {none} v ≤ u := by rw [← e]; exact (res_le _ _).trans qu
  have ok : Agrees (insert x S) B (matrix u) := read_square all (by rw [hv.eq] at vr; exact vr)
  have a : firstLimit ∈ S := sub (mem_range_self ())
  exact (ok.test_eq (Or.inl rfl) (Or.inr hb)).trans ((hit b hb).trans
    ((ag.test_eq a hb).symm.trans (ok.test_eq (Or.inr a) (Or.inr hb)).symm))

end TT.Start
