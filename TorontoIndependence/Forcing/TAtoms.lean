import TorontoIndependence.Forcing.TTree

/-!
# The two countable factors
-/
open Set Function
namespace TT.Tree
universe u

@[ext] structure FiniteData {A : Type u} (ok : A → A → Prop) where
  data : Set A
  fin : data.Finite
  fits : ∀ {a}, a ∈ data → ∀ {b}, b ∈ data → ok a b

variable {A : Type u} {ok : A → A → Prop}

instance : PartialOrder (FiniteData ok) where
  le p q := p.data ⊆ q.data
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := Subset.trans h k
  le_antisymm _ _ h k := FiniteData.ext (Subset.antisymm h k)

instance : OrderBot (FiniteData ok) where
  bot := ⟨∅,finite_empty,by simp⟩
  bot_le _ := empty_subset _

instance [Countable A] : Countable (FiniteData ok) := by
  let f : FiniteData ok → Finset A := fun p => p.fin.toFinset
  apply Function.Injective.countable (f := f)
  intro p q eq
  apply FiniteData.ext
  rw [← p.fin.coe_toFinset,← q.fin.coe_toFinset]
  exact congrArg (fun s : Finset A => (s : Set A)) eq

theorem add_fact (p : FiniteData ok) (a : A) (self : ok a a)
    (pair : ∀ b ∈ p.data, ok a b ∧ ok b a) : ∃ q ≥ p, a ∈ q.data := by
  refine ⟨⟨insert a _,p.fin.insert _,?_⟩,subset_insert _ _,mem_insert _ _⟩
  rintro x (rfl|hx) y (rfl|hy)
  · exact self
  · exact (pair _ hy).1
  · exact (pair _ hx).2
  · exact p.fits hx hy

def Agree (a b : A × Bool) := a.1 = b.1 → a.2 = b.2
abbrev Bits (A : Type u) := FiniteData (Agree (A := A))

def Match (a b : ℕ × ℕ) := a.1 = b.1 ↔ a.2 = b.2
abbrev Bijections := FiniteData Match

theorem splits_bits : Splits (Bits ℕ) := by
  intro p
  obtain ⟨i,hi⟩ := (p.fin.image Prod.fst).exists_notMem
  have each : ∀ b : Bool, ∃ q ≥ p, (i,b) ∈ q.data := by
    intro b
    apply add_fact p _ (fun _ => rfl)
    intro a ha
    have ne : a.1 ≠ i := fun e => hi ⟨a,ha,e⟩
    exact ⟨fun e => (ne e.symm).elim,fun e => (ne e).elim⟩
  obtain ⟨q,pq,e⟩ := each false
  obtain ⟨r,pr,h⟩ := each true
  refine ⟨q,r,pq,pr,?_⟩
  rintro ⟨s,qs,rs⟩
  have bad : false = true := s.fits (qs e) (rs h) rfl
  cases bad

theorem splits_match : Splits Bijections := by
  intro p
  obtain ⟨i,hi⟩ := (p.fin.image Prod.fst).exists_notMem
  have each : ∀ b ∉ Prod.snd '' p.data, ∃ q ≥ p, (i,b) ∈ q.data := by
    intro b hb
    apply add_fact p (i,b) (iff_of_true rfl rfl)
    intro a ha
    have ne : a.1 ≠ i := fun e => hi ⟨a,ha,e⟩
    have diff : a.2 ≠ b := fun e => hb ⟨a,ha,e⟩
    simp [Match,ne,diff,ne.symm,diff.symm]
  obtain ⟨b,hb⟩ := (p.fin.image Prod.snd).exists_notMem
  obtain ⟨c,hc⟩ := ((p.fin.image Prod.snd).insert b).exists_notMem
  obtain ⟨q,pq,e⟩ := each b hb
  obtain ⟨r,pr,h⟩ := each c (fun m => hc (Or.inr m))
  refine ⟨q,r,pq,pr,?_⟩
  rintro ⟨s,qs,rs⟩
  exact hc (Or.inl ((s.fits (qs e) (rs h)).mp rfl).symm)

theorem factors :
    (∃ f : List ℕ → Bijections, Codes f) ∧ (∃ g : List ℕ → Bits ℕ, Codes g) :=
  ⟨splits_match.codes,splits_bits.codes⟩

end TT.Tree
