import TorontoIndependence.Forcing.TPartition
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Reading a varying countable block as a copy of the natural numbers

Fix an injection of the ground set of candidates into the natural
numbers. At a condition count only the candidates currently in the
block with smaller index. This rule stabilizes locally. Each number is
assigned on a dense family of conditions.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT

variable {I : Type 1} {S : Set I} {D : Set (Layer I)} {T : Scene I}
variable {Y : Subname I} {c : Classes I} {p : Q I} {b : Block I}

abbrev Address (I : Type 1) := Block I × ℕ
abbrev Addressing (I : Type 1) := Pt I → Q I → Address I

structure Numbering (S : Set I) (D : Set (Layer I)) (c : Classes I) (n : Addressing I) : Prop where
  reads : ∀ x, Name D (n x)
  first : ∀ x p, (n x p).1 = c x p
  one : ∀ x y, On S x → On S y → ∀ p a, Holds p (n x) a → Holds p (n y) a → x = y
  onto : ∀ p a, ∃ q ≥ p, ∃ x, On S x ∧ Holds q (n x) a

namespace Numbering
variable {n : Addressing I}
theorem level (h : Numbering S D c n) {x : Pt I} {a : Address I} (m : Holds p (n x) a) :
    Holds p (c x) a.1 := by
  intro q pq
  rw [← h.first,m _ pq]

theorem code (h : Numbering S D c n) {x : Pt I} (m : FixedAt p (n x)) :
    FixedAt p (c x) := (h.level m).fixed

def OrderKey (S : Set I) (c : Classes I) (j : Block I → Pt I → ℕ) :=
  ∀ b, InjOn (j b) (Candidates S c b)

theorem key (hc : Partition S D T Y c) : ∃ j, OrderKey S c j := by
  classical
  have ex : ∀ b, ∃ f : Pt I → ℕ, InjOn f (Candidates S c b) := by
    intro b
    have := (hc.small b).to_subtype
    obtain ⟨f,inj⟩ := Countable.exists_injective_nat (Candidates S c b)
    refine ⟨fun x => if h : x ∈ Candidates S c b then f ⟨x,h⟩ else 0,?_⟩
    intro x hx y hy e
    simp only [dif_pos hx,dif_pos hy] at e
    exact congrArg Subtype.val (inj e)
  choose j ok using ex
  exact ⟨j,ok⟩

variable {j : Block I → Pt I → ℕ}

def prior (S : Set I) (c : Classes I) (j : Block I → Pt I → ℕ) (b : Block I)
    (p : Q I) (x : Pt I) := {y ∈ Candidates S c b | j b y < j b x ∧ c y p = b}

noncomputable def number (S : Set I) (c : Classes I) (j : Block I → Pt I → ℕ) : Addressing I :=
  fun x p => (c x p,(prior S c j (c x p) p x).ncard)

theorem box (hj : OrderKey S c j) (b : Block I) (k : ℕ) :
    {z ∈ Candidates S c b | j b z ≤ k}.Finite :=
  (finite_Iic k).of_injOn (fun _ h => h.2) ((hj b).mono fun _ h => h.1)

theorem prior_fin (hj : OrderKey S c j) (b : Block I) (p : Q I) (x : Pt I) :
    (prior S c j b p x).Finite :=
  (box hj b (j b x)).subset fun _ h => ⟨h.1,h.2.1.le⟩

theorem prior_lt (hj : OrderKey S c j) {x y : Pt I} (hx : x ∈ Candidates S c b)
    (eq : c x p = b) (lt : j b x < j b y) :
    (prior S c j b p x).ncard < (prior S c j b p y).ncard := by
  apply ncard_lt_ncard _ (prior_fin hj b p y)
  refine ⟨fun z h => ⟨h.1,h.2.1.trans lt,h.2.2⟩,?_⟩
  intro sub
  exact (lt_irrefl (j b x)) (sub (a := x) ⟨hx,lt,eq⟩).2.1

theorem unique (hj : OrderKey S c j) {x y : Pt I}
    (hx : x ∈ Candidates S c b) (hy : y ∈ Candidates S c b)
    (ex : c x p = b) (ey : c y p = b)
    (e : (prior S c j b p x).ncard = (prior S c j b p y).ncard) : x = y := by
  rcases lt_trichotomy (j b x) (j b y) with lt|eq|gt
  · exact ((prior_lt hj hx ex lt).ne e).elim
  · exact hj b hx hy eq
  · exact ((prior_lt hj hy ey gt).ne e.symm).elim

theorem agrees {q : Q I} {k : ℕ} {x : Pt I}
    (fix : ∀ y ∈ {z ∈ Candidates S c b | j b z ≤ k}, FixedAt p (c y))
    (pq : p ≤ q) (le : j b x ≤ k) : prior S c j b q x = prior S c j b p x := by
  ext y
  constructor
  · rintro ⟨hy,lt,e⟩
    exact ⟨hy,lt,(fix y ⟨hy,lt.le.trans le⟩ q pq).symm.trans e⟩
  · rintro ⟨hy,lt,e⟩
    exact ⟨hy,lt,(fix y ⟨hy,lt.le.trans le⟩ q pq).trans e⟩

theorem read (hc : Partition S D T Y c) (hj : OrderKey S c j) (x : Pt I) :
    Name D (number S c j x) := by
  constructor
  · intro q
    have eq : ∀ y, c y (res D q) = c y q := fun y => (hc.reads y).uses q
    simp only [number,prior,eq]
  · intro p
    obtain ⟨q,pq,fx⟩ := (hc.reads x).stable p
    obtain ⟨v,qv,fix⟩ := decideMany (box hj (c x q) (j (c x q) x)) c
      (fun y _ => (hc.reads y).stable) q
    refine ⟨v,pq.trans qv,?_⟩
    intro w vw
    simp only [number,fx w (qv.trans vw),fx v qv,agrees (x := x) fix vw le_rfl]

theorem many (hc : Partition S D T Y c) (p : Q I) (b : Block I) (k : ℕ) :
    ∃ q ≥ p, ∃ F : Set (Pt I), F.Finite ∧ F.ncard = k ∧
      ∀ x ∈ F, On S x ∧ Holds q (c x) b := by
  induction k with
  | zero => exact ⟨p,le_rfl,∅,finite_empty,ncard_empty _, by simp⟩
  | succ k ih =>
    obtain ⟨q,pq,F,fin,sz,all⟩ := ih
    obtain ⟨y,hy,ne,v,qv,h⟩ := hc.many b q _ fin
    refine ⟨v,pq.trans qv,insert y F,fin.insert _,by rw [ncard_insert_of_notMem ne fin,sz],?_⟩
    rintro x (rfl|hx)
    · exact ⟨hy,h⟩
    · exact ⟨(all x hx).1,(all x hx).2.mono qv⟩

theorem positions (hj : OrderKey S c j) (b : Block I) (p : Q I) (k : ℕ) :
    let F := {x ∈ Candidates S c b | j b x ≤ k ∧ c x p = b}
    (fun x => (prior S c j b p x).ncard) '' F = Iio F.ncard := by
  intro F
  have fin : F.Finite := (box hj b k).subset fun _ h => ⟨h.1,h.2.1⟩
  have inj : InjOn (fun x => (prior S c j b p x).ncard) F :=
    fun _ hx _ hy e => unique hj hx.1 hy.1 hx.2.2 hy.2.2 e
  apply eq_of_subset_of_ncard_le _ _ (finite_Iio _)
  · rintro _ ⟨x,hx,rfl⟩
    apply ncard_lt_ncard _ fin
    refine ⟨fun _ h => ⟨h.1,h.2.1.le.trans hx.2.1,h.2.2⟩,?_⟩
    exact fun sub => (lt_irrefl _) (sub hx).2.1
  · have size : ∀ t : ℕ, (Iio t).ncard = t := by
      intro t
      rw [ncard_eq_toFinset_card _ (finite_Iio t),
        show (finite_Iio t).toFinset = Finset.Iio t by ext i; simp,Nat.card_Iio]
    rw [inj.ncard_image,size]

theorem find (hc : Partition S D T Y c) (hj : OrderKey S c j) (p : Q I)
    (b : Block I) (n : ℕ) : ∃ q ≥ p, ∃ x, On S x ∧ Holds q (number S c j x) (b,n) := by
  obtain ⟨q,pq,G,fg,sz,all⟩ := many hc p b (n+1)
  obtain ⟨k,high⟩ := (fg.image (j b)).exists_le
  obtain ⟨v,qv,fix⟩ := decideMany (box hj b k) c (fun x _ => (hc.reads x).stable) q
  let F := {x ∈ Candidates S c b | j b x ≤ k ∧ c x v = b}
  have sub : G ⊆ F := fun x hx =>
    ⟨⟨(all x hx).1,q,(all x hx).2⟩,high _ (mem_image_of_mem _ hx),(all x hx).2 v qv⟩
  have fin : F.Finite := (box hj b k).subset fun _ h => ⟨h.1,h.2.1⟩
  have lt : n < F.ncard := Nat.lt_of_succ_le (sz.ge.trans (ncard_le_ncard sub fin))
  have mem : n ∈ (fun x => (prior S c j b v x).ncard) '' F := by
    rw [show _ = Iio F.ncard from positions hj b v k]
    exact lt
  obtain ⟨x,hx,eq⟩ := mem
  refine ⟨v,pq.trans qv,x,hx.1.1,?_⟩
  intro w vw
  have cx := (fix x ⟨hx.1,hx.2.1⟩ w vw).trans hx.2.2
  simp only [number,cx,agrees (x := x) fix vw hx.2.1,eq]

theorem exists_num (hc : Partition S D T Y c) : ∃ n, Numbering S D c n := by
  obtain ⟨j,hj⟩ := key hc
  refine ⟨number S c j,read hc hj,fun _ _ => rfl,?_,?_⟩
  · rintro x y sx sy p ⟨b,k⟩ hx hy
    have u : Holds p (c x) b := fun r pr => congrArg Prod.fst (hx r pr)
    have v : Holds p (c y) b := fun r pr => congrArg Prod.fst (hy r pr)
    apply unique hj ⟨sx,p,u⟩ ⟨sy,p,v⟩ u.now v.now
    have e := congrArg Prod.snd (hx.now.trans hy.now.symm)
    simpa only [number,u.now,v.now] using e
  · rintro p ⟨b,k⟩
    exact find hc hj p b k

end Numbering
end TT
