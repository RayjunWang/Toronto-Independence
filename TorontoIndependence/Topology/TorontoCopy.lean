import TorontoIndependence.Topology.TorontoExtension

/-!
# The extension of finite bit conditions in the copy step

A point is a pair consisting of an old point and a label.  Bits are assigned
to (point, natural number).  A finite condition decides only finitely many
bits.  All forcing statements remain in the manuscript.  The results here
produce finite extensions for arbitrary prescribed tests, with no cardinal
restriction on the space, the labels, or the group.
-/

namespace TorontoCopy
open Set Filter Topology TorontoExtension
universe u v w r
variable {P : Type u} {X : Type u} {L : Type v} {J : Type w} {I : Type r}

abbrev Bits (P : Type*) := Set (P × ℕ × Bool)

structure Good (p : Bits P) : Prop where
  fin : p.Finite
  agree : ∀ {x n i j}, (x,n,i) ∈ p → (x,n,j) ∈ p → i = j

def Ext (p : Bits P) (B : P → ℕ → Bool) :=
  ∀ x n i, (x,n,i) ∈ p → B x n = i

theorem full {p : Bits P} (hp : Good p) : ∃ B, Ext p B := by
  classical
  refine ⟨fun x n => decide ((x,n,true) ∈ p),?_⟩
  intro x n i hi
  cases i with
  | true => simpa using hi
  | false =>
    have h : (x,n,true) ∉ p := fun h => Bool.noConfusion (hp.agree h hi)
    simp [h]

/-- The graph specifies the source point on which to copy bits and the
reference point from which to take them. -/
theorem put {p : Bits P} (hp : Good p) {R : Set (P × P)} (fr : R.Finite)
    {N : Set ℕ} (fn : N.Finite) (B : P → ℕ → Bool)
    (unq : ∀ {x y z}, (x,y) ∈ R → (x,z) ∈ R → y = z)
    (fits : ∀ {x y}, (x,y) ∈ R → ∀ n ∈ N, ∀ i, (x,n,i) ∈ p → B y n = i) :
    ∃ q : Bits P, Good q ∧ p ⊆ q ∧
      ∀ x y, (x,y) ∈ R → ∀ n ∈ N, (x,n,B y n) ∈ q := by
  let S := (fun t : (P × P) × ℕ => (t.1.1,t.2,B t.1.2 t.2)) '' (R ×ˢ N)
  have fs : S.Finite := (fr.prod fn).image _
  have source : ∀ {x n i}, (x,n,i) ∈ S → ∃ y, (x,y) ∈ R ∧ n ∈ N ∧ B y n = i := by
    rintro x n i ⟨⟨⟨u,v⟩,k⟩,⟨hu,hk⟩,hs⟩
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl,rfl,rfl⟩ := hs
    exact ⟨v,hu,hk,rfl⟩
  refine ⟨p ∪ S,⟨hp.fin.union fs,?_⟩,subset_union_left,?_⟩
  · rintro x n i j (hi|hi) (hj|hj)
    · exact hp.agree hi hj
    · obtain ⟨y,hy,hn,rfl⟩ := source hj
      exact (fits hy n hn i hi).symm
    · obtain ⟨y,hy,hn,rfl⟩ := source hi
      exact fits hy n hn j hj
    · obtain ⟨y,hy,_,rfl⟩ := source hi
      obtain ⟨z,hz,_,rfl⟩ := source hj
      rw [unq hy hz]
  · exact fun x y h n hn => Or.inr ⟨((x,y),n),⟨h,hn⟩,rfl⟩

def act (h : X ≃ X) (x : X × L) : X × L := (h x.1,x.2)

variable {K H : Set (X ≃ X)} [TopologicalSpace X] [T2Space X]
variable [Finite J]

/-- After shrinking the neighborhoods at finitely many reference points,
all inequalities between finitely many transformed points persist. -/
theorem shrink (hk : K.Finite) (hc : ∀ h ∈ K, Continuous h) (z : J → X) :
    ∃ W : J → Set X, (∀ j, W j ∈ 𝓝 (z j)) ∧
      ∀ i j, ∀ h ∈ K, ∀ k ∈ K, ∀ x ∈ W i, ∀ y ∈ W j, h x = k y → h (z i) = k (z j) := by
  let A := ⋃ h ∈ K, h '' range z
  have fa : A.Finite := hk.biUnion fun h _ => (finite_range _).image _
  have mem : ∀ h ∈ K, ∀ j, h (z j) ∈ A :=
    fun h hh j => mem_biUnion hh (mem_image_of_mem h (mem_range_self j))
  obtain ⟨V,hv,sep⟩ := fa.t2_separation
  let W := fun j => ⋂ h ∈ K, h ⁻¹' V (h (z j))
  refine ⟨W,?_,?_⟩
  · intro j
    exact (biInter_mem hk).mpr (fun h hh =>
      (hc h hh).continuousAt.preimage_mem_nhds ((hv (h (z j))).2.mem_nhds (hv _).1))
  · intro i j h hh k h' x hx y hy he
    have a : h x ∈ V (h (z i)) := mem_iInter₂.mp hx h hh
    have b : k y ∈ V (k (z j)) := mem_iInter₂.mp hy k h'
    by_contra ne
    exact disjoint_left.mp (sep (mem h hh i) (mem k h' j) ne) (he ▸ a) b


def graph (K : Set (X ≃ X)) (x z : J → X × L) :=
  ⋃ h ∈ K, range fun j => (act h (x j),act h (z j))

omit [TopologicalSpace X] [T2Space X] in
theorem fill_tests {p : Bits (X × L)} (hp : Good p) (hk : K.Finite)
    {N : Set ℕ} (fn : N.Finite) (x z : J → X × L) (B : (X × L) → ℕ → Bool)
    (unq : ∀ i j, ∀ h ∈ K, ∀ k ∈ K, act h (x i) = act k (x j) →
      act h (z i) = act k (z j))
    (fits : ∀ j, ∀ h ∈ K, ∀ n ∈ N, ∀ i, (act h (x j),n,i) ∈ p → B (act h (z j)) n = i) :
    ∃ q : Bits (X × L), Good q ∧ p ⊆ q ∧ ∀ j, ∀ h ∈ K, ∀ n ∈ N,
      (act h (x j),n,B (act h (z j)) n) ∈ q := by
  have ff : (graph K x z).Finite := hk.biUnion fun _ _ => finite_range _
  have fg : ∀ {a b}, (a,b) ∈ graph K x z →
      ∃ j, ∃ h ∈ K, act h (x j) = a ∧ act h (z j) = b := by
    intro a b he
    obtain ⟨h,hh,j,eq⟩ := mem_iUnion₂.mp he
    exact ⟨j,h,hh,Prod.mk.inj eq⟩
  have uniq : ∀ {a b c}, (a,b) ∈ graph K x z → (a,c) ∈ graph K x z → b = c := by
    intro a b c hab hac
    obtain ⟨i,h,hh,hi,rfl⟩ := fg hab
    obtain ⟨j,k,hk',hj,rfl⟩ := fg hac
    exact unq i j h hh k hk' (hi.trans hj.symm)
  have ok : ∀ {a b}, (a,b) ∈ graph K x z →
      ∀ n ∈ N, ∀ i, (a,n,i) ∈ p → B b n = i := by
    intro a b he
    obtain ⟨j,h,hh,rfl,rfl⟩ := fg he
    exact fits j h hh
  obtain ⟨q,hq,sub,good⟩ := put hp ff fn B uniq ok
  exact ⟨q,hq,sub,fun j h hh => good _ _ (mem_biUnion hh (mem_range_self j))⟩

/-- Approximation of a lifted tuple with all finite tests. The earlier
witness tuple is retained with a single fixed zero label. -/
theorem copy_extension (group : OldGroup H) (inc : K ⊆ H)
    (hk : K.Finite) (hc : ∀ h ∈ K, Continuous h)
    {D : Set (J → X)} {z : J → X} {c : J → I} (ca : Approx H D z c)
    (o : L) (l : J → L) (labels : ∀ i j, c i = c j → l i = l j)
    (U : J → Set X) (hu : ∀ j, U j ∈ 𝓝 (z j)) {F : Set (X × L)} (ff : F.Finite)
    {p : Bits (X × L)} (hp : Good p) {N : Set ℕ} (fn : N.Finite)
    (B : (X × L) → ℕ → Bool) :
    ∃ (q : Bits (X × L)) (d : J → X), Good q ∧ p ⊆ q ∧ d ∈ D ∧
      (∀ j, d j ∈ U j ∧ (d j,o) ∉ F) ∧
      (∀ i j, c i ≠ c j → ∀ h ∈ K, act h (d i,o) ≠ (d j,o)) ∧
      ∀ j, ∀ h ∈ K, ∀ n ∈ N, (act h (d j,o),n,B (act h (z j,l j)) n) ∈ q := by
  obtain ⟨W,hw,sep⟩ := shrink hk hc z
  let S := (fun t : (X × L) × ℕ × Bool => t.1.1) '' p
  have fs : S.Finite := hp.fin.image _
  let A := Prod.fst '' F ∪ ⋃ h ∈ K, h ⁻¹' S
  have fa : A.Finite := (ff.image _).union
    (hk.biUnion fun h _ => fs.preimage h.injective.injOn)
  let G := K ∪ (fun t : (X ≃ X) × (X ≃ X) => t.1.trans t.2.symm) '' (K ×ˢ K)
  have fg : G.Finite := hk.union ((hk.prod hk).image _)
  have gs : G ⊆ H := by
    rintro _ (old|⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩)
    · exact inc old
    · exact group.mul (inc ha) (group.inv (inc hb))
  obtain ⟨d,hd,hits,diff⟩ := ca (fun j => U j ∩ W j)
    (fun j => inter_mem (hu j) (hw j)) A fa G fg gs
  let x := fun j => (d j,o)
  let t := fun j => (z j,l j)
  have unq : ∀ i j, ∀ h ∈ K, ∀ k ∈ K, act h (x i) = act k (x j) →
      act h (t i) = act k (t j) := by
    intro i j h hh k hh' he
    have eq : h (d i) = k (d j) := congrArg Prod.fst he
    apply Prod.ext (sep i j h hh k hh' _ (hits i).1.2 _ (hits j).1.2 eq)
    apply labels
    by_contra ne
    exact diff i j ne (h.trans k.symm) (Or.inr ⟨(h,k),⟨hh,hh'⟩,rfl⟩)
      (k.symm_apply_eq.mpr eq)
  have fit : ∀ j, ∀ h ∈ K, ∀ n ∈ N, ∀ i, (act h (x j),n,i) ∈ p → B (act h (t j)) n = i := by
    intro j h hh n _ i hi
    exact ((hits j).2 (Or.inr (mem_biUnion hh ⟨_,hi,rfl⟩))).elim
  obtain ⟨q,hq,hsub,test⟩ := fill_tests hp hk fn x t B unq fit
  refine ⟨q,d,hq,hsub,hd,fun j => ⟨(hits j).1.1,fun h => (hits j).2 (Or.inl ⟨_,h,rfl⟩)⟩,?_,test⟩
  exact fun i j ne h hh he => diff i j ne h (Or.inl hh) (congrArg Prod.fst he)


/-- For an exterior block, countably many reserved labels over each member
of a dense set suffice. Any finite set of forbidden points can be omitted. -/
theorem reserve (hk : K.Finite) (hc : ∀ h ∈ K, Continuous h)
    {T : Set X} {z : X} (hz : z ∈ closure T)
    (labels : X → Set L) (many : ∀ t ∈ T, (labels t).Infinite)
    (u : L) {U : Set X} (hu : U ∈ 𝓝 z) {F : Set (X × L)} (ff : F.Finite)
    {p : Bits (X × L)} (hp : Good p) {N : Set ℕ} (fn : N.Finite)
    (B : (X × L) → ℕ → Bool) :
    ∃ (q : Bits (X × L)) (t : X) (l : L), Good q ∧ p ⊆ q ∧
      t ∈ T ∧ t ∈ U ∧ l ∈ labels t ∧ (t,l) ∉ F ∧
      ∀ h ∈ K, ∀ n ∈ N, (act h (t,l),n,B (act h (z,u)) n) ∈ q := by
  obtain ⟨W,hw,sep⟩ := shrink hk hc (fun _ : Unit => z)
  obtain ⟨t,⟨htu,htw⟩,ht⟩ := mem_closure_iff_nhds.mp hz _ (inter_mem hu (hw ()))
  have bad := (ff.image Prod.snd).union
    (hp.fin.image (fun a : (X × L) × ℕ × Bool => a.1.2))
  obtain ⟨l,hl,avoid⟩ := (many t ht).exists_notMem_finite bad
  have uniq : ∀ h ∈ K, ∀ k ∈ K, act h (t,l) = act k (t,l) →
      act h (z,u) = act k (z,u) := by
    intro h hh k hk' he
    exact Prod.ext (sep () () h hh k hk' _ htw _ htw (congrArg Prod.fst he)) rfl
  have fits : ∀ h ∈ K, ∀ n ∈ N, ∀ i, (act h (t,l),n,i) ∈ p → B (act h (z,u)) n = i := by
    intro h _ n _ i hi
    exact (avoid (Or.inr ⟨_,hi,rfl⟩)).elim
  obtain ⟨q,hq,sub,test⟩ := fill_tests hp hk fn (fun _ : Unit => (t,l)) (fun _ => (z,u)) B
    (fun _ _ => uniq) (fun _ => fits)
  exact ⟨q,t,l,hq,sub,ht,htu,hl,fun h => avoid (Or.inl ⟨_,h,rfl⟩),test ()⟩


/-- List of marks with the earlier condition and the later reference
condition. The later transformations can vary between lists. Assume that
earlier moving entries have avoided the finitely many unwanted cross hits. -/
theorem marked_copy (hk : K.Finite) (id : Equiv.refl X ∈ K) (hc : ∀ h ∈ K, Continuous h)
    (z : J → X × L) {p : Bits (X × L)} {N : Set ℕ} (fn : N.Finite)
    {B : (X × L) → ℕ → Bool} (hb : Ext p B)
    (U : J → Set X) (hu : ∀ j, U j ∈ 𝓝 (z j).1) :
    ∃ W : J → Set X, (∀ j, W j ∈ 𝓝 (z j).1) ∧
    ∀ (x : J → X × L) (q : Bits (X × L)), Good (p ∪ q) →
      (∀ j, (x j).1 ∈ W j) →
      (∀ i j, (x i).2 = (x j).2 → (z i).2 = (z j).2) →
      (∀ a n b, (a,n,b) ∈ q → ∃ j, x j = a ∧ (z j,n,b) ∈ p) →
      (∀ j, ∀ h ∈ K, act h (x j) ∈ Prod.fst '' p → x j = z j) →
      (∀ j, (x j).1 ∈ U j) ∧
      ∃ r : Bits (X × L), Good r ∧ p ∪ q ⊆ r ∧
        ∀ j, ∀ h ∈ K, ∀ n ∈ N, (act h (x j),n,B (act h (z j)) n) ∈ r := by
  obtain ⟨W,hw,sep⟩ := shrink hk hc (fun j => (z j).1)
  refine ⟨fun j => U j ∩ W j,fun j => inter_mem (hu j) (hw j),?_⟩
  intro x q good hit labs mark cross
  have unq : ∀ i j, ∀ h ∈ K, ∀ k ∈ K, act h (x i) = act k (x j) →
      act h (z i) = act k (z j) := by
    intro i j h hh k hk' he
    exact Prod.ext (sep i j h hh k hk' _ (hit i).2 _ (hit j).2 (congrArg Prod.fst he))
      (labs i j (Prod.mk.inj he).2)
  refine ⟨fun j => (hit j).1,fill_tests good hk fn x z B unq ?_⟩
  rintro j h hh n _ b (hp | hq)
  · rw [← cross j h hh ⟨_,hp,rfl⟩]
    exact hb _ _ _ hp
  · obtain ⟨i,he,hi⟩ := mark _ _ _ hq
    have eq : act h (z j) = z i := unq j i h hh (Equiv.refl X) id he.symm
    rw [eq]
    exact hb _ _ _ hi

omit [TopologicalSpace X] [T2Space X] in
/-- Excluding bad earlier indices in the preceding lemma costs only
finitely many indices when every entry is constant or moving injectively. -/
theorem cross_hits {A : Type*} (hk : K.Finite) {p : Bits (X × L)} (fp : p.Finite)
    (x : A → J → X × L) (z : J → X × L)
    (pat : ∀ j, (∀ i, x i j = z j) ∨ Function.Injective (fun i => x i j)) :
    ∃ F : Set A, F.Finite ∧ ∀ i ∉ F, ∀ j, ∀ h ∈ K, act h (x i j) ∈ Prod.fst '' p →
      x i j = z j := by
  let bad := fun j h => {i | x i j ≠ z j ∧ act h (x i j) ∈ Prod.fst '' p}
  have fb : ∀ j h, (bad j h).Finite := by
    intro j h
    rcases pat j with he|inj
    · simp [bad,he]
    · have fi : Function.Injective (fun i => act h (x i j)) := by
        intro a b he
        exact inj (Prod.ext (h.injective (congrArg Prod.fst he)) (Prod.mk.inj he).2)
      exact ((fp.image Prod.fst).preimage fi.injOn).subset (fun _ hp => hp.2)
  refine ⟨⋃ j, ⋃ h ∈ K, bad j h,finite_iUnion (fun j => hk.biUnion (fun h _ => fb j h)),?_⟩
  intro i hi j h hh mem
  by_contra ne
  exact hi (mem_iUnion.mpr ⟨j,mem_biUnion hh ⟨ne,mem⟩⟩)

end TorontoCopy
