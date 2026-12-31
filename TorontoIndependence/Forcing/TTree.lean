import TorontoIndependence.Forcing.TMain

/-!
# A common dense tree for countable atomless posets

Use the information order, with the least condition at the root.
At depth n every node has a countably infinite maximal antichain of
children. If possible one of the children refines the nth condition.
-/
open Set Function
namespace TT.Tree
universe u
variable {α : Type u} [PartialOrder α]

def Linked (p q : α) := ∃ r, p ≤ r ∧ q ≤ r

theorem Linked.flip {p q : α} (h : Linked p q) : Linked q p := by
  obtain ⟨r,a,b⟩ := h
  exact ⟨r,b,a⟩

def Splits (α : Type u) [PartialOrder α] :=
  ∀ p : α, ∃ q r, p ≤ q ∧ p ≤ r ∧ ¬ Linked q r

def Anti (A : Set α) := ∀ p ∈ A, ∀ q ∈ A, Linked p q → p = q

theorem Splits.many (h : Splits α) (p : α) :
    ∃ A : Set α, A.Infinite ∧ Anti A ∧ ∀ q ∈ A, p ≤ q := by
  choose a b l r bad using h
  let t := fun n : ℕ => b^[n] p
  have step : ∀ i, t i ≤ t (i+1) := by
    intro i
    simp only [t,Function.iterate_succ_apply']
    exact r _
  have mono := monotone_nat_of_le_succ step
  let f := fun n => a (t n)
  have dis : ∀ i j, i < j → ¬ Linked (f i) (f j) := by
    intro i j lt e
    obtain ⟨s,u,v⟩ := e
    apply bad (t i)
    refine ⟨s,u,?_⟩
    have eq : b (t i) = t (i+1) := (Function.iterate_succ_apply' b i p).symm
    exact eq.le.trans ((mono lt).trans ((l _).trans v))
  have same : ∀ i j, Linked (f i) (f j) → i = j := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun g => dis _ _ g e.flip) (le_of_not_gt fun g => dis _ _ g e)
  have inj : Injective f := fun i j e => same _ _ ⟨_,e.le,le_rfl⟩
  refine ⟨range f,infinite_range_of_injective inj,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ link
    exact congrArg f (same _ _ link)
  · rintro _ ⟨i,rfl⟩
    exact (show p ≤ t i from mono (Nat.zero_le i)).trans (l _)

theorem maximal {A : Set α} (h : Anti A) (p : α) (ext : ∀ q ∈ A, p ≤ q) :
    ∃ B : Set α, A ⊆ B ∧ Anti B ∧ (∀ q ∈ B, p ≤ q) ∧
      ∀ r ≥ p, ∃ q ∈ B, Linked q r := by
  let D := {B : Set α | Anti B ∧ ∀ q ∈ B, p ≤ q}
  have upper : ∀ c ⊆ D, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ B ∈ D, ∀ s ∈ c, s ⊆ B := by
    intro c inc hc _
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ hs => subset_sUnion_of_mem hs⟩
    · intro u hu v hv
      obtain ⟨s,hs,us⟩ := mem_sUnion.mp hu
      obtain ⟨t,ht,vt⟩ := mem_sUnion.mp hv
      obtain ⟨w,hw,sw,tw⟩ := hc.directedOn s hs t ht
      exact (inc hw).1 _ (sw us) _ (tw vt)
    · intro q hq
      obtain ⟨s,hs,qs⟩ := mem_sUnion.mp hq
      exact (inc hs).2 _ qs
  obtain ⟨B,ab,m⟩ := zorn_subset_nonempty D upper A ⟨h,ext⟩
  obtain ⟨ac,base⟩ := m.prop
  refine ⟨B,ab,ac,base,?_⟩
  intro r pr
  by_contra! bad
  have u : insert r B ∈ D := by
    constructor
    · rintro a (rfl|ha) b (e|hb) k
      · exact Eq.symm e
      · exact (bad _ hb k.flip).elim
      · subst b
        exact (bad _ ha k).elim
      · exact ac _ ha _ hb k
    · rintro a (rfl|ha)
      · exact pr
      · exact base _ ha
  have mem : r ∈ B := m.le_of_ge u (subset_insert _ _) (mem_insert _ _)
  exact bad r mem ⟨r,le_rfl,le_rfl⟩

structure Fan (p t : α) (f : ℕ → α) : Prop where
  above : ∀ n, p ≤ f n
  apart : ∀ n m, Linked (f n) (f m) → n = m
  covers : ∀ u ≥ p, ∃ n, Linked (f n) u
  hits : Linked p t → ∃ n, t ≤ f n

theorem Splits.fan [Countable α] (h : Splits α) (p t : α) :
    ∃ f : ℕ → α, Fan p t f := by
  classical
  have target : ∃ u ≥ p, Linked p t → t ≤ u := by
    by_cases k : Linked p t
    · obtain ⟨u,v,w⟩ := k
      exact ⟨u,v,fun _ => w⟩
    · exact ⟨p,le_rfl,fun e => (k e).elim⟩
  obtain ⟨u,pu,tu⟩ := target
  obtain ⟨A,inf,ac,above⟩ := h.many u
  obtain ⟨B,ab,dis,base,cover⟩ := maximal ac p fun q hq => pu.trans (above q hq)
  have : Infinite B := infinite_coe_iff.mpr (inf.mono ab)
  obtain ⟨den⟩ := nonempty_denumerable_iff.mpr (And.intro (inferInstance : Countable B) this)
  let e := (Denumerable.eqv B).symm
  refine ⟨fun n => (e n).val,⟨fun n => base _ (e n).property,?_,?_,?_⟩⟩
  · intro n m k
    exact e.injective (Subtype.ext (dis _ (e n).property _ (e m).property k))
  · intro r pr
    obtain ⟨q,hq,k⟩ := cover r pr
    obtain ⟨n,eq⟩ := e.surjective ⟨q,hq⟩
    exact ⟨n,by rw [eq]; exact k⟩
  · intro k
    obtain ⟨q,hq⟩ := inf.nonempty
    obtain ⟨n,eq⟩ := e.surjective ⟨q,ab hq⟩
    exact ⟨n,by rw [eq]; exact (tu k).trans (above q hq)⟩


def along (f : ℕ → α → ℕ → α) : List ℕ → ℕ → α → α
  | [], _, p => p
  | i :: s, n, p => along f s (n+1) (f n p i)

variable {f : ℕ → α → ℕ → α} {w : ℕ → α}

def Fans (f : ℕ → α → ℕ → α) (w : ℕ → α) := ∀ n p, Fan p (w n) (f n p)

theorem Fans.up (h : Fans f w) (s : List ℕ) (n : ℕ) (p : α) :
    p ≤ along f s n p := by
  induction s generalizing n p with
  | nil => exact le_rfl
  | cons i s ih => exact ((h n p).above i).trans (ih _ _)

theorem Fans.prefix (h : Fans f w) (s t : List ℕ) (n : ℕ) (p : α) :
    along f s n p ≤ along f t n p ↔ List.IsPrefix s t := by
  induction s generalizing t n p with
  | nil => exact ⟨fun _ => List.nil_prefix,fun _ => h.up _ _ _⟩
  | cons i s ih =>
    cases t with
    | nil =>
      rw [List.prefix_nil]
      refine ⟨fun e => ?_,by simp⟩
      have bad := (h n p).apart i (i+1)
        ⟨_,((h.up s (n+1) (f n p i)).trans e).trans ((h n p).above (i+1)),le_rfl⟩
      exact (Nat.ne_of_lt (Nat.lt_succ_self i) bad).elim
    | cons j t =>
      simp only [along,List.cons_prefix_cons]
      constructor
      · intro e
        have eq := (h n p).apart i j ⟨_,(h.up _ _ _).trans e,h.up _ _ _⟩
        subst j
        exact ⟨rfl,(ih _ _ _).mp e⟩
      · rintro ⟨rfl,lt⟩
        exact (ih _ _ _).mpr lt

theorem Fans.hit (h : Fans f w) (k n : ℕ) (p t : α)
    (idx : w (n+k) = t) (link : Linked p t) : ∃ s, t ≤ along f s n p := by
  induction k generalizing p n with
  | zero =>
    rw [Nat.add_zero] at idx
    subst t
    obtain ⟨i,e⟩ := (h n p).hits link
    exact ⟨[i],e⟩
  | succ k ih =>
    obtain ⟨r,pr,tr⟩ := link
    obtain ⟨i,s,ls,rs⟩ := (h n p).covers r pr
    obtain ⟨a,ha⟩ := ih (n+1) (f n p i) (by rwa [show n+1+k = n+k.succ by omega])
      ⟨s,ls,tr.trans rs⟩
    exact ⟨i :: a,ha⟩

variable [OrderBot α]

structure Codes (e : List ℕ → α) : Prop where
  root : e [] = ⊥
  order : ∀ s t, e s ≤ e t ↔ List.IsPrefix s t
  dense : ∀ p, ∃ s, p ≤ e s

theorem Splits.codes [Countable α] (h : Splits α) :
    ∃ e : List ℕ → α, Codes e := by
  obtain ⟨w,onto⟩ := exists_surjective_nat α
  choose f hf using fun n p => h.fan p (w n)
  have fans : Fans f w := hf
  refine ⟨fun s => along f s 0 ⊥,⟨rfl,fun s t => fans.prefix s t 0 ⊥,?_⟩⟩
  intro p
  obtain ⟨k,e⟩ := onto p
  exact fans.hit k 0 ⊥ p (by simpa using e) ⟨p,bot_le,le_rfl⟩

end TT.Tree
