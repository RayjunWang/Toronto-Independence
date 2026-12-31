import TorontoIndependence.Topology.TorontoCopy
import Mathlib.Topology.Clopen
open Set Topology Filter TorontoCopy TorontoExtension
universe u v w r

/-!
# Dense sets for the approximation criterion

The two main results do not assume that a starting condition has already
decided the target tests.  Given any condition, they produce an extension
and one witness which works for every total assignment through it. This
is the density statement used for each ground-model finite test.
-/

namespace TorontoDense
variable {X : Type u} {I : Type v} {J : Type w} {L : Type r}
variable {T p q : Reln X} {K H : Set (X ≃ X)}

def Total (T : Reln X) := ∀ b x, {y | Edge T b x y}.Infinite

theorem total_matching {Γ Λ : Type*} {s t : X → Code Γ Λ}
    (left : ∀ c, {x | s x = c}.Infinite) (right : ∀ c, {x | t x = c}.Infinite) :
    Total (matched s t) := by
  intro b x
  cases b
  · exact (right (s x)).mono (fun y h => Eq.symm h)
  · exact left (t x)

def Extends (g : X ≃ X) (p : Reln X) := ∀ x y, (x,y) ∈ p → g x = y

def actOne (g : X ≃ X) (x : X) : Letter X → X
  | .old h => h x
  | .jump false => g x
  | .jump true => g.symm x

def eval (g : X ≃ X) (x : X) : List (Letter X) → X
  | [] => x
  | l :: w => eval g (actOne g x l) w

theorem eval_of_run {g : X ≃ X} (ok : Extends g p) {x y : X} {w : List (Letter X)}
    (path : Run K p x w y) : eval g x w = y := by
  induction path with
  | nil => rfl
  | @cons a b c l w step _ ih =>
    have he : actOne g a l = b := by
      cases l with
      | old h => exact step.2
      | jump t =>
        cases t
        · exact ok a b step
        · exact g.symm_apply_eq.mpr (ok b a step).symm
    rw [eval,he,ih]

theorem run_mono (sub : p ⊆ q) {x y : X} {w : List (Letter X)}
    (path : Run K p x w y) : Run K q x w y := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (step.mono sub) ih

/-- The forward and backward totality dense sets. -/
theorem get_edge (total : Total T) (ok : Valid T p) (b : Bool) (x : X) :
    ∃ q, Valid T q ∧ p ⊆ q ∧ ∃ y, Edge q b x y := by
  by_cases ex : ∃ y, Edge p b x y
  · exact ⟨p,ok,Subset.rfl,ex⟩
  obtain ⟨y,hy,fresh⟩ := (total b x).exists_notMem_finite (ends_fin ok.fin)
  exact ⟨_,ok.add hy ex fresh,subset_insert _ _,y,mem_insert _ _⟩

def Allowed (K : Set (X ≃ X)) (w : List (Letter X)) :=
  ∀ h, Letter.old h ∈ w → h ∈ K

theorem decide_path (total : Total T) (ok : Valid T p) (x : X) {w : List (Letter X)}
    (legal : Allowed K w) :
    ∃ q, Valid T q ∧ p ⊆ q ∧ ∃ y, Run K q x w y := by
  induction w generalizing p x with
  | nil => exact ⟨_,ok,Subset.rfl,x,.nil x⟩
  | cons l w ih =>
    have ex : ∃ q, Valid T q ∧ p ⊆ q ∧ ∃ y, Step K q x l y := by
      cases l with
      | jump b => exact get_edge total ok b x
      | old h => exact ⟨p,ok,Subset.rfl,h x,legal h (List.mem_cons_self),rfl⟩
    obtain ⟨q,v,s,y,hy⟩ := ex
    obtain ⟨r,t,u,z,walk⟩ := ih v y (fun h e => legal h (List.mem_cons_of_mem l e))
    exact ⟨r,t,s.trans u,z,.cons (hy.mono u) walk⟩

theorem decide_all (total : Total T) (ok : Valid T p)
    {A : Set (X × List (Letter X))} (fin : A.Finite)
    (legal : ∀ a ∈ A, Allowed K a.2) :
    ∃ q, Valid T q ∧ p ⊆ q ∧ ∀ a ∈ A, ∃ y, Run K q a.1 a.2 y := by
  classical
  induction A,fin using Set.Finite.induction_on generalizing p with
  | empty => exact ⟨_,ok,Subset.rfl,by simp⟩
  | @insert a A _ _ ih =>
    obtain ⟨q,hq,sub,ex⟩ := ih ok (fun d hd => legal d (Or.inr hd))
    obtain ⟨r,hr,inc,y,hy⟩ := decide_path total hq a.1 (legal a (mem_insert _ _))
    refine ⟨r,hr,sub.trans inc,?_⟩
    rintro b (rfl|hb)
    · exact ⟨_,hy⟩
    · obtain ⟨t,ht⟩ := ex b hb
      exact ⟨t,run_mono inc ht⟩


variable [Finite J] [TopologicalSpace X] [T2Space X]
variable {D : Set (J → X)} {z : J → X} {c : J → I}

omit [T2Space X] in
/-- Equality of all tests from a finite set of clopens is a neighborhood
condition. This lets one work without guessing the signs of the tests. -/
theorem cell {B : Set (Set X)} (fin : B.Finite) (cl : ∀ V ∈ B, IsClopen V) (a : X) :
    {u | ∀ V ∈ B, u ∈ V ↔ a ∈ V} ∈ 𝓝 a := by
  have ok : ∀ V ∈ B, ∀ᶠ u in 𝓝 a, u ∈ V ↔ a ∈ V := by
    intro V h
    by_cases ha : a ∈ V
    · exact ((cl V h).isOpen.eventually_mem ha).mono (fun _ hu => iff_of_true hu ha)
    · exact ((cl V h).compl.isOpen.eventually_mem ha).mono (fun _ hu => iff_of_false hu ha)
  exact (eventually_all_finite fin).mpr ok

/-- A dense family of finite matchings for one tuple test. We simultaneously
guarantee agreement of all clopens, and separation for every tested word
between different parts. No inequality at the reference tuple is assumed. -/
theorem perm_dense {Γ Λ : Type*} [LinearOrder Γ] {s t : X → Code Γ Λ}
    (src : Side s) (dst : Side t) (total : Total (matched s t))
    (group : OldGroup H) (inc : K ⊆ H) (hk : K.Finite) (hc : ∀ h ∈ K, Continuous h)
    (ca : Approx H D z c) (hp : Valid (matched s t) p)
    {W : Set (List (Letter X))} (fw : W.Finite) (legal : ∀ w ∈ W, Allowed K w)
    {B : Set (Set X)} (fb : B.Finite) (cl : ∀ V ∈ B, IsClopen V)
    {F : Set X} (ff : F.Finite) :
    ∃ q d, Valid (matched s t) q ∧ p ⊆ q ∧ d ∈ D ∧ (∀ j, d j ∉ F) ∧
      ∀ g : X ≃ X, Extends g q → ∀ i, ∀ w ∈ W,
        (∀ V ∈ B, eval g (d i) w ∈ V ↔ eval g (z i) w ∈ V) ∧
        ∀ j, c i ≠ c j → eval g (d i) w ≠ d j := by
  obtain ⟨n,len⟩ := (fw.image List.length).exists_le
  obtain ⟨r,hr,pr,dec⟩ := decide_all total hp ((finite_range z).prod fw)
    (fun a ha => legal a.2 ha.2)
  obtain ⟨q,d,R,hq,rq,hd,avoid,apart,sim⟩ :=
    avoidance_extension group inc hk hc hr (supply src dst hr.legal) ca
      (fun a => {u | ∀ V ∈ B, u ∈ V ↔ a ∈ V}) (cell fb cl) ff n
  refine ⟨q,d,hq,pr.trans rq,hd,avoid,?_⟩
  intro g ext i w hw
  obtain ⟨a,ref⟩ := dec (z i,w) ⟨mem_range_self i,hw⟩
  obtain ⟨y,run,ok,mark⟩ := sim i w a (len _ (mem_image_of_mem _ hw)) ref
  rw [eval_of_run ext run,eval_of_run ext (run_mono rq ref)]
  refine ⟨ok,?_⟩
  intro j ne he
  obtain ⟨v,hv,_,mark'⟩ := sim j [] _ (Nat.zero_le _) (.nil _)
  have e : d j = v := eval_of_run ext hv
  exact ne (apart mark ((he.trans e).symm ▸ mark'))


omit [TopologicalSpace X] [T2Space X] in
theorem decide_bits {p : Bits (X × L)} (hp : Good p) {N : Set ℕ} (fn : N.Finite)
    (hk : K.Finite) (t : J → X × L) :
    ∃ (r : Bits (X × L)) (B : X × L → ℕ → Bool), Good r ∧ p ⊆ r ∧
    ∀ j, ∀ h ∈ K, ∀ n ∈ N, (act h (t j),n,B (act h (t j)) n) ∈ r := by
  obtain ⟨B,ext⟩ := full hp
  obtain ⟨r,hr,sub,ok⟩ :=
    fill_tests hp hk fn t t B (fun _ _ _ _ _ _ he => he)
      (fun _ _ _ _ _ _ he => ext _ _ _ he)
  exact ⟨r,B,hr,sub,ok⟩

/-- The uniform copy-step density assertion. The tuple d receives the
zero label in every coordinate while the reference labels are constant
only within each part of the partition. -/
theorem bit_dense (group : OldGroup H) (inc : K ⊆ H) (hk : K.Finite)
    (hc : ∀ h ∈ K, Continuous h) (ca : Approx H D z c)
    (o : L) (l : J → L) (labels : ∀ i j, c i = c j → l i = l j)
    (U : J → Set X) (hu : ∀ j, U j ∈ 𝓝 (z j)) {F : Set (X × L)} (ff : F.Finite)
    {p : Bits (X × L)} (hp : Good p) {N : Set ℕ} (fn : N.Finite) :
    ∃ (q : Bits (X × L)) (d : J → X), Good q ∧ p ⊆ q ∧ d ∈ D ∧
      (∀ j, d j ∈ U j ∧ (d j,o) ∉ F) ∧
      (∀ i j, c i ≠ c j → ∀ h ∈ K, act h (d i,o) ≠ (d j,o)) ∧
      ∀ b, Ext q b → ∀ j, ∀ h ∈ K, ∀ n ∈ N, b (act h (d j,o)) n = b (act h (z j,l j)) n := by
  obtain ⟨r,B,hr,pr,dec⟩ := decide_bits hp fn hk (fun j => (z j,l j))
  obtain ⟨q,d,hq,rq,hd,hit,av,test⟩ := copy_extension group inc hk hc ca o l labels U hu ff hr fn B
  refine ⟨q,d,hq,pr.trans rq,hd,hit,av,?_⟩
  exact fun _ ext j h hh n hn =>
    (ext _ _ _ (test j h hh n hn)).trans (ext _ _ _ (rq (dec j h hh n hn))).symm

theorem reserve_dense (hk : K.Finite) (hc : ∀ h ∈ K, Continuous h)
    {T : Set X} {u : X} (hz : u ∈ closure T)
    (labels : X → Set L) (many : ∀ t ∈ T, (labels t).Infinite)
    (v : L) {U : Set X} (hu : U ∈ 𝓝 u) {F : Set (X × L)} (ff : F.Finite)
    {p : Bits (X × L)} (hp : Good p) {N : Set ℕ} (fn : N.Finite) :
    ∃ (q : Bits (X × L)) (t : X) (l : L), Good q ∧ p ⊆ q ∧
      t ∈ T ∧ t ∈ U ∧ l ∈ labels t ∧ (t,l) ∉ F ∧
      ∀ b, Ext q b → ∀ h ∈ K, ∀ n ∈ N, b (act h (t,l)) n = b (act h (u,v)) n := by
  obtain ⟨r,B,hr,pr,dec⟩ := decide_bits hp fn hk (fun _ : Unit => (u,v))
  obtain ⟨q,t,l,hq,rq,ht,hit,lab,av,test⟩ := reserve hk hc hz labels many v hu ff hr fn B
  refine ⟨q,t,l,hq,pr.trans rq,ht,hit,lab,av,?_⟩
  exact fun _ ext h hh n hn =>
    (ext _ _ _ (test h hh n hn)).trans (ext _ _ _ (rq (dec () h hh n hn))).symm

end TorontoDense
