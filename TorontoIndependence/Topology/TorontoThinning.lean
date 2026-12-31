import TorontoIndependence.Topology.TorontoHS
open Filter Set Topology TorontoExtension TorontoRanks TorontoCopy TorontoHS
universe u v w r

/-!
# Thinning rows of finite marks

The argument works directly with the countable ordinals.  It includes a
version of the delta-system argument with ordered moving coordinates and a
version allowing countably many annotations at each fixed coordinate.
-/
namespace TorontoThinning
variable {X : Type u} {J : Type v} {C : Type w} {W : Type r}

def Big (S : Set Rk) := ¬ S.Countable

theorem everything : Big univ := by
  intro ct
  obtain ⟨a,up⟩ := bound ct id
  exact (lt_irrefl a) (up a (mem_univ a))

theorem Big.inhabited {S : Set Rk} (h : Big S) : S.Nonempty := by
  by_contra he
  rw [not_nonempty_iff_eq_empty] at he
  exact h (he.symm ▸ countable_empty)

theorem constant_on {S : Set Rk} (h : Big S) [Countable C] (color : Rk → C) :
    ∃ T ⊆ S, Big T ∧ ∀ i ∈ T, ∀ j ∈ T, color i = color j := by
  let fiber := fun c => {i ∈ S | color i = c}
  have ex : ∃ c, Big (fiber c) := by
    by_contra! bad
    have ct : ∀ c, (fiber c).Countable := fun c => not_not.mp (bad c)
    exact h ((countable_iUnion ct).mono fun i hi => mem_iUnion.mpr ⟨color i,show i ∈ fiber (color i) from ⟨hi,rfl⟩⟩)
  obtain ⟨c,hc⟩ := ex
  exact ⟨fiber c,fun _ hi => hi.1,hc,fun _ hi _ hj => hi.2.trans hj.2.symm⟩

theorem walk {S : Set Rk} (big : Big S) (ban : Rk → Set Rk)
    (fb : ∀ i, (ban i).Countable) {F : Set Rk} (ff : F.Countable) :
    ∃ g : Rk → Rk, StrictMono g ∧ (∀ a, g a ∈ S ∧ g a ∉ F) ∧
      ∀ a b, a < b → g b ∉ ban (g a) := by
  classical
  have smallLe : ∀ i, (Iic i : Set Rk).Countable := by
    intro i
    apply ((Set.countable_coe_iff.mp (small i)).insert i).mono
    exact fun x hx => (show x ≤ i from hx).eq_or_lt
  have next : ∀ (a : Rk) (p : ∀ i, i < a → Rk), ∃ j,
      (j ∈ S ∧ j ∉ F) ∧ (∀ i, ∀ h : i < a, p i h < j ∧ j ∉ ban (p i h)) := by
    intro a p
    have := small a
    let M := fun i : Iio a => Iic (p i i.2) ∪ ban (p i i.2)
    have ct : (F ∪ ⋃ i, M i).Countable :=
      ff.union (countable_iUnion fun i => (smallLe _).union (fb _))
    have exists_free : ∃ j ∈ S, j ∉ F ∪ ⋃ i, M i := by
      by_contra! bad
      exact big (ct.mono bad)
    obtain ⟨j,hj,hf⟩ := exists_free
    refine ⟨j,⟨hj,fun h => hf (Or.inl h)⟩,?_⟩
    intro i hi
    have skip : j ∉ M ⟨i,hi⟩ := fun h => hf (Or.inr (mem_iUnion.mpr ⟨_,h⟩))
    exact ⟨lt_of_not_ge fun le => skip (Or.inl le),fun hb => skip (Or.inr hb)⟩
  choose step hs using next
  let g := wellFounded_lt.fix (C := fun _ : Rk => Rk) step
  have ok : ∀ a, (g a ∈ S ∧ g a ∉ F) ∧ ∀ i, i < a → g i < g a ∧ g a ∉ ban (g i) := by
    intro a
    have e : g a = step a (fun i _ => g i) := wellFounded_lt.fix_eq _ _
    rw [e]
    exact hs _ _
  exact ⟨g,fun _ _ lt => ((ok _).2 _ lt).1,fun a => (ok a).1,
    fun _ _ lt => ((ok _).2 _ lt).2⟩

theorem homogeneous [Countable C] (color : Rk → C) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∀ i j, color (g i) = color (g j) := by
  obtain ⟨T,_,big,same⟩ := constant_on everything color
  obtain ⟨g,up,mem,_⟩ := walk big (fun _ => ∅) (fun _ => countable_empty) countable_empty
  exact ⟨g,up,fun i j => same _ (mem i).1 _ (mem j).1⟩


def Fixed (S : Set Rk) (f : Rk → J → X) (j : J) :=
  ∀ a ∈ S, ∀ b ∈ S, f a j = f b j

def Rare (S : Set Rk) (f : Rk → J → X) (j : J) :=
  ∀ x, {a ∈ S | f a j = x}.Countable

theorem split (f : Rk → J → X) {M : Set J} (fm : M.Finite) :
    ∃ S : Set Rk, Big S ∧ ∀ j ∈ M, Fixed S f j ∨ Rare S f j := by
  classical
  induction M,fm using Set.Finite.induction_on with
  | empty => exact ⟨univ,everything,by simp⟩
  | @insert j M _ _ ih =>
    obtain ⟨S,bs,cs⟩ := ih
    by_cases own : Rare S f j
    · exact ⟨S,bs,fun i hi => by
        rcases hi with rfl | mem
        · exact Or.inr own
        · exact cs i mem⟩
    unfold Rare at own
    push Not at own
    obtain ⟨x,bx⟩ := own
    let T := {a ∈ S | f a j = x}
    refine ⟨T,bx,?_⟩
    intro i hi
    rcases hi with rfl | mem
    · exact Or.inl (fun _ h _ k => h.2.trans k.2.symm)
    rcases cs i mem with yes | no
    · exact Or.inl (fun _ h _ k => yes _ h.1 _ k.1)
    · exact Or.inr (fun y => by
        apply (no y).mono
        intro a h
        exact ⟨h.1.1,h.2⟩)

/-- Every row has the same fixed positions. A moving entry misses the
prescribed small sets at all earlier entries and at all fixed positions. -/
structure Rows (x : Rk → J → X) (root : Set J) (cone : X → Set X) : Prop where
  same : ∀ j ∈ root, ∀ a b, x a j = x b j
  new : ∀ j ∉ root, ∀ a b, a < b → ∀ i, x b j ∉ cone (x a i)
  off : ∀ j ∉ root, ∀ b a, ∀ i ∈ root, x b j ∉ cone (x a i)

theorem thin [Finite J] (x : Rk → J → X) (cone : X → Set X)
    (smallCone : ∀ z, (cone z).Countable) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∃ root, Rows (fun i => x (g i)) root cone := by
  obtain ⟨S,big,pattern⟩ := split x finite_univ
  obtain ⟨r,hr⟩ := big.inhabited
  let root := {j | Fixed S x j}
  let ban := fun a => {b ∈ S | ∃ j ∉ root, ∃ i, x b j ∈ cone (x a i)}
  have fb : ∀ a, (ban a).Countable := by
    intro a
    let A := fun j i => ⋃ c ∈ cone (x a i), {b ∈ S | x b j = c}
    have ct : (⋃ j ∈ rootᶜ, ⋃ i, A j i).Countable := by
      apply (finite_univ.subset (subset_univ _)).countable.biUnion
      intro j hj
      have rare := (pattern j (mem_univ j)).resolve_left hj
      exact countable_iUnion fun i => (smallCone _).biUnion fun c _ => rare c
    apply ct.mono
    rintro b ⟨hb,j,hj,i,hit⟩
    exact mem_iUnion₂.mpr ⟨j,hj,mem_iUnion.mpr ⟨i,
      mem_iUnion₂.mpr ⟨_,hit,show b ∈ {b ∈ S | x b j = x b j} from ⟨hb,rfl⟩⟩⟩⟩
  obtain ⟨g,up,mem,av⟩ := walk big ban fb (fb r)
  refine ⟨g,up,root,⟨?_,?_,?_⟩⟩
  · exact fun j hj a b => hj _ (mem a).1 _ (mem b).1
  · exact fun j hj a b lt i hit => av a b lt ⟨(mem b).1,j,hj,i,hit⟩
  · intro j hj b a i hi hit
    have eq : x (g a) i = x r i := hi _ (mem a).1 _ hr
    exact (mem b).2 ⟨(mem b).1,j,hj,i,eq ▸ hit⟩


theorem ordered [Finite J] (x : Rk → J → Rk) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∃ root, Rows (fun i => x (g i)) root Iic := by
  refine thin x Iic ?_
  intro a
  apply ((Set.countable_coe_iff.mp (small a)).insert a).mono
  exact fun x hx => (show x ≤ a from hx).eq_or_lt

variable {x : Rk → J → X} {root : Set J}

theorem Rows.reindex {cone : X → Set X} (h : Rows x root cone)
    {g : Rk → Rk} (up : StrictMono g) : Rows (fun i => x (g i)) root cone :=
  ⟨fun j hj _ _ => h.same j hj _ _,fun j hj _ _ lt => h.new j hj _ _ (up lt),
   fun j hj _ _ i hi => h.off j hj _ _ i hi⟩

theorem Rows.collision (h : Rows x root (fun y => {y})) {a b : Rk} (ab : a < b)
    {i j : J} (eq : x a i = x b j) : i ∈ root ∧ j ∈ root := by
  have jr : j ∈ root := by
    by_contra ne
    exact h.new j ne a b ab i eq.symm
  exact ⟨by
    by_contra ne
    exact h.off i ne a b j jr eq, jr⟩

theorem Rows.pattern (h : Rows x root (fun y => {y})) :
    ∀ j, (∀ a b, x a j = x b j) ∨ Function.Injective (fun i => x i j) := by
  intro j
  by_cases hj : j ∈ root
  · exact Or.inl (h.same j hj)
  right
  intro a b he
  rcases lt_trichotomy a b with ab|ab|ab
  · exact (hj (h.collision ab he).1).elim
  · exact ab
  · exact (hj (h.collision ab he.symm).1).elim

/-- Countably many annotations are possible at each point. Make them
constant on all fixed positions, retaining the order and disjointness. -/
theorem annotated [Finite J] (vals : Rk → J → W) (key : W → X)
    (ct : ∀ y, {v | key v = y}.Countable) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∃ root,
      Rows (fun a j => key (vals (g a) j)) root (fun y => {y}) ∧
      ∀ j ∈ root, ∀ a b, vals (g a) j = vals (g b) j := by
  obtain ⟨f,up,R,hr⟩ := thin (fun a j => key (vals a j)) (fun y => {y}) countable_singleton
  let zero : Rk := ⟨0,Ordinal.omega_pos _⟩
  let P := fun i : R => {v | key v = key (vals (f zero) i.val)}
  have hf : ∀ i, Countable (P i) := fun i => (ct _).to_subtype
  let code := fun a (i : R) => (⟨vals (f a) i.val,hr.same _ i.2 a zero⟩ : P i)
  obtain ⟨g,inc,eq⟩ := homogeneous code
  refine ⟨f ∘ g,up.comp inc,R,hr.reindex inc,?_⟩
  intro i hi a b
  exact congrArg (Subtype.val : P ⟨i,hi⟩ → W) (congrFun (eq a b) ⟨i,hi⟩)


/-- Enumerate a sequence of arbitrary finite sets after restricting to
rows of one size. This also covers empty supports. -/
theorem enumerate (p : Rk → Set W) (hp : ∀ a, (p a).Finite) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∃ n : ℕ, ∃ m : Rk → Fin n → W,
      ∀ a, range (m a) = p (g a) := by
  classical
  have size : ∀ a, ∃ n : ℕ, Nonempty (p a ≃ Fin n) := by
    intro a
    have := (hp a).to_subtype
    exact Finite.exists_equiv_fin _
  choose n hn using size
  obtain ⟨g,up,same⟩ := homogeneous n
  let k := n (g ⟨0,Ordinal.omega_pos _⟩)
  have en : ∀ i, Nonempty (p (g i) ≃ Fin k) := by
    intro i
    rw [show k = n (g i) from same _ _]
    exact hn _
  let h := fun i => (en i).some.symm
  refine ⟨g,up,k,fun i => Subtype.val ∘ (h i),?_⟩
  intro i
  rw [range_comp,(h i).surjective.range_eq,image_univ,Subtype.range_coe]

/-- Any two rows in a thinned sequence agree on all common keys, even
when more than one element of each row uses a key. -/
theorem thin_keys (p : Rk → Set W) (hp : ∀ a, (p a).Finite)
    (key : W → X) (ct : ∀ y, {v | key v = y}.Countable) :
    ∃ g : Rk → Rk, StrictMono g ∧
      ∀ a b, a < b → ∀ u ∈ p (g a), ∀ v ∈ p (g b), key u = key v →
        u ∈ p (g b) ∧ v ∈ p (g a) := by
  obtain ⟨f,hf,n,m,eq⟩ := enumerate p hp
  obtain ⟨g,hg,R,rows,same⟩ := annotated m key ct
  refine ⟨f ∘ g,hf.comp hg,?_⟩
  intro a b lt u hu v hv he
  simp only [Function.comp_apply,← eq] at hu hv ⊢
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  obtain ⟨hi,hj⟩ := rows.collision (i := i) (j := j) lt he
  exact ⟨⟨i,same i hi b a⟩,⟨j,same j hj a b⟩⟩


/-- Finite functions assigning countably many alternatives at each
coordinate have the required pairwise compatibility on uncountably many rows. -/
theorem product [Countable C] (p : Rk → Set (X × C))
    (hp : ∀ a, (p a).Finite)
    (unique : ∀ a z i j, (z,i) ∈ p a → (z,j) ∈ p a → i = j) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∀ a b, a < b →
      ∀ z i j, (z,i) ∈ p (g a) → (z,j) ∈ p (g b) → i = j := by
  have ct : ∀ y, {v : X × C | v.1 = y}.Countable :=
    fun y => ((countable_singleton y).prod (countable_univ (α := C))).mono
      (by intro e he; exact ⟨he,mem_univ _⟩)
  obtain ⟨g,hg,same⟩ := thin_keys p hp Prod.fst ct
  exact ⟨g,hg,fun a b lt z i j hi hj =>
    unique _ _ _ _ (same a b lt _ hi _ hj rfl).1 hj⟩

theorem bits (p : Rk → Bits X) (good : ∀ i, Good (p i)) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∀ a b, a < b → Good (p (g b) ∪ p (g a)) := by
  have ct : ∀ y, {v : X × ℕ × Bool | v.1 = y}.Countable :=
    fun y => ((countable_singleton y).prod (countable_univ (α := ℕ × Bool))).mono
      (by intro e he; exact ⟨he,mem_univ _⟩)
  obtain ⟨g,hg,same⟩ := thin_keys p (fun i => (good i).fin) Prod.fst ct
  refine ⟨g,hg,fun a b lt => ⟨(good _).fin.union (good _).fin,?_⟩⟩
  rintro x n i j (hi|hi) (hj|hj)
  · exact (good _).agree hi hj
  · exact (good _).agree hi (same a b lt _ hj _ hi rfl).1
  · exact (good _).agree (same a b lt _ hi _ hj rfl).1 hj
  · exact (good _).agree hi hj

/-- Knaster's property for the legal block matchings. Both source and
target blocks are required to be countable, even if their index set is large. -/
theorem matchings {s t : X → C} (sc : ∀ c, {x | s x = c}.Countable)
    (tc : ∀ c, {x | t x = c}.Countable)
    (p : Rk → Reln X) (hp : ∀ i, Valid {e : X × X | s e.1 = t e.2} (p i)) :
    ∃ g : Rk → Rk, StrictMono g ∧
      ∀ a b, a < b → Valid {e : X × X | s e.1 = t e.2} (p (g b) ∪ p (g a)) := by
  let T := {e : X × X | s e.1 = t e.2}
  let Q := fun a => (Subtype.val : T → X × X) ⁻¹' p a
  have fin : ∀ a, (Q a).Finite :=
    fun a => (hp a).fin.preimage Subtype.val_injective.injOn
  let key := fun y : T => s y.val.1
  have ct : ∀ c, {v | key v = c}.Countable := by
    intro c
    apply (((sc c).prod (tc c)).preimage (Subtype.val_injective (p := fun x => x ∈ T))).mono
    intro v h
    exact ⟨h,Eq.trans (Eq.symm v.property) h⟩
  obtain ⟨g,hg,same⟩ := thin_keys Q fin key ct
  refine ⟨g,hg,?_⟩
  intro a b lt
  have cross : ∀ {d x y z}, Edge (p (g a)) d x y → Edge (p (g b)) d x z → y = z := by
    intro d x y z h1 h2
    let v : T := ⟨_,(hp _).legal h1⟩
    let w : T := ⟨_,(hp _).legal h2⟩
    have eq : key v = key w := by
      cases d
      · rfl
      · exact (show s y = t x from (hp _).legal h1).trans
          (show t x = s z from Eq.symm ((hp _).legal h2))
    exact (hp _).uniq (b := d) (x := x) (same a b lt v h1 w h2 eq).1 h2
  refine ⟨(hp _).fin.union (hp _).fin,union_subset (hp _).legal (hp _).legal,?_⟩
  rintro d x y z (h1|h1) (h2|h2)
  · exact (hp _).uniq (b := d) (x := x) h1 h2
  · exact (cross (d := d) (x := x) h2 h1).symm
  · exact cross (d := d) (x := x) h1 h2
  · exact (hp _).uniq (b := d) (x := x) h1 h2


end TorontoThinning
