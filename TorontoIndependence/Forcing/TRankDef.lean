import TorontoIndependence.Forcing.TScene
/-!
# Naming countable ranks

Rank at a condition is the least upper witness attainable on some
stronger condition. Once attained, this minimum cannot change. On a
point with ordinal a only genuine points of ordinals at most a need
be tested, and the point itself is excluded.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT

abbrev Subname (I : Type 1) := Rk → Q I → Bool
abbrev Level (I : Type 1) := Pt I → Q I → Rk
abbrev Previous (I : Type 1) := Rk → Q I → Rk

variable {I : Type 1} {S : Set I} {D : Set (Layer I)} {T : Scene I}
variable {p q : Q I} {x : Pt I} {F : Set (Test I)}
variable {Y : Subname I} {R : Previous I} {r : Level I} {b : Rk}

structure Large (D : Set (Layer I)) (Y : Subname I) : Prop where
  reads : ∀ a, Name D (Y a)
  more : ∀ p : Q I, ∀ b, ∃ q ≥ p, ∃ a > b, Holds q (Y a) true

theorem Large.whole (D : Set (Layer I)) : Large D (fun _ _ => true) := by
  refine ⟨fun _ => Name.const _ _,?_⟩
  intro p b
  obtain ⟨a,ba⟩ := larger b
  exact ⟨_,le_rfl,a,ba,fun _ _ => rfl⟩

def Bounds (Y : Subname I) (R : Previous I) (x : Pt I) (b : Rk)
    (F : Set (Test I)) (p : Q I) :=
  ∀ a ≤ x.ord, root a ≠ x → ∀ q ≥ p, Holds q (Y a) true → FixedAt q (R a) →
    Above q (fun v => Cell F v (root a) x) → R a q < b

theorem Bounds.mono (h : Bounds Y R x b F p) (e : p ≤ q) : Bounds Y R x b F q :=
  fun _ a n _ d => h _ a n _ (e.trans d)

def Choices (D : Set (Layer I)) (T : Scene I) (Y : Subname I) (R : Previous I)
    (x : Pt I) (p : Q I) : Set Rk :=
  {b | ∃ q ≥ res D p, Over D q ∧ ∃ F ⊆ T.tests, F.Finite ∧ Bounds Y R x b F q}

theorem Choices.ne (D : Set (Layer I)) (T : Scene I) (Y : Subname I) (R : Previous I)
    (x : Pt I) (p : Q I) : (Choices D T Y R x p).Nonempty := by
  have ct : (Iic x.ord).Countable := by
    apply ((Set.countable_coe_iff.mp (TorontoHS.small x.ord)).insert x.ord).mono
    exact fun _ h => (show _ ≤ x.ord from h).eq_or_lt
  have ct' := ct.biUnion (fun a _ => outcomes (R a))
  obtain ⟨b,hb⟩ := bound ct' id
  refine ⟨b,_,le_rfl,res_over _ _,∅,empty_subset _,finite_empty,?_⟩
  intro a le ne q _ _ fix _
  exact hb _ (mem_iUnion₂.mpr ⟨a,le,⟨q,fix⟩⟩)

noncomputable def least (D : Set (Layer I)) (T : Scene I) (Y : Subname I) (R : Previous I)
    (x : Pt I) (p : Q I) : Rk :=
  wellFounded_lt.min _ (Choices.ne D T Y R x p)

theorem least.mem (D : Set (Layer I)) (T : Scene I) (Y : Subname I) (R : Previous I)
    (x : Pt I) (p : Q I) : least D T Y R x p ∈ Choices D T Y R x p :=
  wellFounded_lt.min_mem _ _

theorem least.le (h : b ∈ Choices D T Y R x p) : least D T Y R x p ≤ b :=
  le_of_not_gt (wellFounded_lt.not_lt_min _ h)

theorem least.mono (e : res D p ≤ res D q) : least D T Y R x p ≤ least D T Y R x q := by
  obtain ⟨v,hv,ok,f,i,j,g⟩ := least.mem D T Y R x q
  exact least.le ⟨v,e.trans hv,ok,f,i,j,g⟩

theorem least.uses (D : Set (Layer I)) (T : Scene I) (Y : Subname I) (R : Previous I)
    (x : Pt I) : Uses D (least D T Y R x) := by
  intro p
  exact le_antisymm (least.mono (res_res Subset.rfl p).le)
    (least.mono (res_res Subset.rfl p).ge)

theorem least.realize (D : Set (Layer I)) (T : Scene I) (Y : Subname I) (R : Previous I)
    (x : Pt I) (p : Q I) :
    ∃ q ≥ p, FixedAt q (least D T Y R x) ∧
      ∃ F ⊆ T.tests, F.Finite ∧ Bounds Y R x (least D T Y R x q) F q := by
  obtain ⟨u,le,over,f,inc,fin,bd⟩ := least.mem D T Y R x p
  obtain ⟨q,pq,e,_⟩ := attach le
  have uq : u ≤ q := by rw [← over.eq,← e]; exact res_le _ _
  have ok : Holds q (least D T Y R x) (least D T Y R x p) := by
    intro v qv
    have uv : u ≤ res D v := fun _ he => ⟨(uq.trans qv) he,over _ he⟩
    exact le_antisymm (least.le ⟨_,le_rfl,res_over _ _,f,inc,fin,bd.mono uv⟩)
      (least.mono (res_mono D (pq.trans qv)))
  exact ⟨q,pq,ok.fixed,f,inc,fin,ok.now.symm ▸ bd.mono uq⟩

theorem least.name (D : Set (Layer I)) (T : Scene I) (Y : Subname I) (R : Previous I)
    (x : Pt I) : Name D (least D T Y R x) := by
  refine ⟨least.uses _ _ _ _ _,?_⟩
  intro p
  obtain ⟨q,pq,f,_⟩ := least.realize D T Y R x p
  exact ⟨q,pq,f⟩

open Classical in
noncomputable def rule (D : Set (Layer I)) (T : Scene I) (Y : Subname I)
    (a : Rk) (earlier : ∀ i, i < a → Q I → Rk) :=
  least D T Y (fun i => if h : i < a then earlier i h else fun _ => zero) (root a)

noncomputable def oldLevel (D : Set (Layer I)) (T : Scene I) (Y : Subname I) : Previous I :=
  wellFounded_lt.fix (C := fun _ : Rk => Q I → Rk) (rule D T Y)

noncomputable def rank (D : Set (Layer I)) (T : Scene I) (Y : Subname I) : Level I :=
  least D T Y (oldLevel D T Y)

theorem least.root_eq {a : Rk} {R' : Previous I}
    (eq : ∀ i < a, R i = R' i) : least D T Y R (root a) = least D T Y R' (root a) := by
  have sub : ∀ U V : Previous I, (∀ i < a, U i = V i) → ∀ p : Q I,
      Choices D T Y U (root a) p ⊆ Choices D T Y V (root a) p := by
    rintro U V same p k ⟨v,le,ov,F,inc,fin,bd⟩
    refine ⟨v,le,ov,F,inc,fin,?_⟩
    intro i ia diff q vq y hv hit
    have lt : i < a := lt_of_le_of_ne ia (fun e => diff (congrArg root e))
    rw [← same _ lt] at hv ⊢
    exact bd i ia diff q vq y hv hit
  funext p
  exact le_antisymm (least.le (sub _ _ (fun i h => (eq i h).symm) p (least.mem _ _ _ _ _ _)))
    (least.le (sub _ _ eq p (least.mem _ _ _ _ _ _)))

theorem oldLevel.eq (D : Set (Layer I)) (T : Scene I) (Y : Subname I) (a : Rk) :
    oldLevel D T Y a = rank D T Y (root a) := by
  have e : oldLevel D T Y a = rule D T Y a (fun i _ => oldLevel D T Y i) :=
    wellFounded_lt.fix_eq _ _
  rw [e]
  apply least.root_eq
  intro i hi
  exact dif_pos hi

theorem rank.eq (D : Set (Layer I)) (T : Scene I) (Y : Subname I) :
    rank D T Y = least D T Y (fun a => rank D T Y (root a)) :=
  congrArg (least D T Y) (funext (oldLevel.eq D T Y))

theorem rank.name (D : Set (Layer I)) (T : Scene I) (Y : Subname I) (x : Pt I) :
    Name D (rank D T Y x) := least.name _ _ _ _ _

end TT
