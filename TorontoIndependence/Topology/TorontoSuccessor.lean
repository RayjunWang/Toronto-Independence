import Mathlib.Data.Finite.Sum
import TorontoIndependence.Topology.TorontoThinning
open Filter Set Topology TorontoExtension TorontoRanks TorontoCopy TorontoHS TorontoThinning
universe u v w r

/-!
# The two comparison theorems before thinning

Starting from arbitrary sequences of finite conditions and rows, take
subsequences, mark the rows, and apply the comparison arguments.
In the applications a forcing condition at an index decides its row,
its neighborhood, and the tests of that neighborhood on that row.
-/
namespace TorontoSuccessor

variable {X : Type u} {J : Type v} {L : Type w}
variable [TopologicalSpace X] [T2Space X] [Finite J]

/-- A common extension for a later row and a strictly earlier row,
with all requested paths from the earlier row approximating the later ones.
The index a is chosen before the later neighborhood tests. -/
theorem matching (x : Rk → J → X) (hs : ∀ n : ℕ, HS ((J ⊕ Bool × Fin n) → X))
    {s t : X → Code Rk L} (src : Side s) (dst : Side t)
    (sc : ∀ c, {v | s v = c}.Countable) (tc : ∀ c, {v | t v = c}.Countable)
    (p : Rk → Reln X) (hp : ∀ a, Valid (matched s t) (p a)) :
    ∃ a : Rk, ∀ K : Set (X ≃ X), K.Finite → (∀ h ∈ K, Continuous h) →
      ∀ U : X → Set X, (∀ y, U y ∈ 𝓝 y) → ∀ n : ℕ, ∃ b < a,
      ∃ r : Reln X, Valid (matched s t) r ∧ p a ∪ p b ⊆ r ∧
        ∀ j (w : List (Letter X)) (y : X), w.length ≤ n → Run K (p a) (x a j) w y →
          ∃ v, Run K r (x b j) w v ∧ v ∈ U y := by
  obtain ⟨f,up,compat⟩ := matchings sc tc p hp
  obtain ⟨g,hg,m,P,en⟩ := enumerate (fun a => p (f a)) (fun a => (hp _).fin)
  let h := f ∘ g
  let y := fun a => Sum.elim (x (h a)) fun t : Bool × Fin m =>
    if t.1 then (P a t.2).2 else (P a t.2).1
  have marks : ∀ a b, ∀ {d u v}, Edge (p (h b)) d u v →
      ∃ i j, y b i = u ∧ y b j = v ∧ Edge (p (h a)) d (y a i) (y a j) := by
    intro a b d u v e
    obtain ⟨k,hk⟩ := ((Set.range_eq_iff _ _).mp (en b)).2 _ e
    have eh : P a k ∈ p (h a) := ((Set.range_eq_iff _ _).mp (en a)).1 k
    cases d
    · refine ⟨.inr (false,k),.inr (true,k),?_,?_,?_⟩
      · exact congrArg Prod.fst hk
      · exact congrArg Prod.snd hk
      · exact eh
    · refine ⟨.inr (true,k),.inr (false,k),?_,?_,?_⟩
      · exact congrArg Prod.snd hk
      · exact congrArg Prod.fst hk
      · exact eh
  obtain ⟨a,hit⟩ := matching_comparison (hs m) y src dst (fun i => p (h i))
    (fun _ => hp _) (fun _ _ lt => compat _ _ (hg lt)) marks
  refine ⟨h a,?_⟩
  intro K hk hc U hu n
  obtain ⟨b,lt,r,valid,sub,path⟩ := hit K hk hc U hu n
  exact ⟨h b,(up.comp hg) lt,r,valid,sub,fun j => path (.inl j)⟩


/-- The copy comparison also holds for arbitrary sequences of conditions
and tuples, allowing separate transformations and bit tests in each row. -/
theorem copy (x : Rk → J → X × L) (hs : ∀ n : ℕ, HS ((J ⊕ Fin n) → X))
    (p : Rk → Bits (X × L)) (hp : ∀ a, Good (p a)) :
    ∃ a : Rk, ∀ K : Set (X ≃ X), K.Finite → Equiv.refl X ∈ K →
      (∀ h ∈ K, Continuous h) → ∀ N : Set ℕ, N.Finite →
      ∀ B, Ext (p a) B → ∀ U : J → Set X, (∀ j, U j ∈ 𝓝 (x a j).1) →
      ∃ b < a, (∀ j, (x b j).1 ∈ U j) ∧
        ∃ r : Bits (X × L), Good r ∧ p a ∪ p b ⊆ r ∧ ∀ j, ∀ h ∈ K, ∀ n ∈ N,
          (act h (x b j),n,B (act h (x a j)) n) ∈ r := by
  obtain ⟨f,up,compat⟩ := bits p hp
  obtain ⟨g,hg,m,P,en⟩ := enumerate (fun a => p (f a)) (fun a => (hp _).fin)
  let y := fun a => Sum.elim (x (f (g a))) fun i => (P a i).1
  let color := fun a => ((fun i => (P a i).2),fun i j => (y a i).2 = (y a j).2)
  obtain ⟨k,hk,co⟩ := homogeneous color
  obtain ⟨l,hl,R,rows⟩ := thin (fun i => y (k i)) (fun z => {z}) countable_singleton
  let r := k ∘ l
  let d := (f ∘ g) ∘ r
  have labs : ∀ a b i j, (y (r b) i).2 = (y (r b) j).2 →
      (y (r a) i).2 = (y (r a) j).2 := by
    intro a b i j e
    have eq : color (r b) = color (r a) := co (l b) (l a)
    exact Eq.mp (congrFun (congrFun (Prod.mk.inj eq).2 i) j) e
  have mark : ∀ a b u n v, (u,n,v) ∈ p (d b) →
      ∃ j, y (r b) j = u ∧ (y (r a) j,n,v) ∈ p (d a) := by
    intro a b u n v he
    obtain ⟨i,ei⟩ := ((Set.range_eq_iff _ _).mp (en (r b))).2 _ he
    refine ⟨.inr i,congrArg Prod.fst ei,?_⟩
    have eq : color (r a) = color (r b) := co (l a) (l b)
    have nv : (P (r a) i).2 = (n,v) :=
      (congrFun (Prod.mk.inj eq).1 i).trans (congrArg Prod.snd ei)
    have ok : P (r a) i ∈ p (d a) := ((Set.range_eq_iff _ _).mp (en (r a))).1 i
    change ((P (r a) i).1,n,v) ∈ p (d a)
    rw [← nv]
    exact ok
  have nb : ∀ a b, b < a → Good (p (d a) ∪ p (d b)) :=
    fun _ _ lt => compat _ _ (hg (hk (hl lt)))
  obtain ⟨a,ha⟩ := copy_comparison (hs m) (fun i => y (r i)) (fun i => p (d i))
    (fun _ => hp _) nb rows.pattern labs mark
  refine ⟨d a,?_⟩
  intro K fin id cont N fn B hb U hu
  let V := Sum.elim U (fun _ : Fin m => univ)
  have hv : ∀ i, V i ∈ 𝓝 (y (r a) i).1 := by
    rintro (j|j)
    · exact hu j
    · exact univ_mem
  obtain ⟨b,lt,hit,q,hq,sub,test⟩ := ha K fin id cont N fn B hb V hv
  exact ⟨d b,up (hg (hk (hl lt))),fun j => hit (.inl j),q,hq,sub,fun j => test (.inl j)⟩

end TorontoSuccessor
