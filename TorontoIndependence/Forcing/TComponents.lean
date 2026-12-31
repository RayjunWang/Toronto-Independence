import TorontoIndependence.Forcing.TDenseIso

/-!
# Reading and writing the coordinates of Q and of the binary product
-/
open Set Function
namespace TT.Tree
variable {I : Type 1}

def qBase (p : Q I) : Bits (BKey I) where
  data := {z | Sum.inl z ∈ p.facts}
  fin := p.fin.preimage Sum.inl_injective.injOn
  fits := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy
    exact p.fit hx hy

def qRow (p : Q I) (k : JKey I) : Bijections where
  data := {z | Sum.inr (k,z) ∈ p.facts}
  fin := p.fin.preimage (f := fun z => Sum.inr (k,z)) (by
    intro a _ b _ h
    exact congrArg Prod.snd (Sum.inr.inj h))
  fits := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ g
    exact p.fit h g rfl

theorem qFinite (p : Q I) : {k | qRow p k ≠ ⊥}.Finite := by
  have fs : (Sum.inr ⁻¹' p.facts).Finite := p.fin.preimage Sum.inr_injective.injOn
  apply (fs.image Prod.fst).subset
  intro k e
  by_contra h
  apply e
  apply FiniteData.ext
  exact eq_empty_of_forall_notMem fun z hz => h ⟨(k,z),hz,rfl⟩

theorem qOrder (p q : Q I) :
    p ≤ q ↔ qBase p ≤ qBase q ∧ ∀ k, qRow p k ≤ qRow q k := by
  constructor
  · intro h
    exact ⟨fun _ a => h a,fun _ _ a => h a⟩
  · rintro ⟨h,k⟩ (z|⟨i,z⟩) m
    · exact h m
    · exact k i m

theorem qMake (b : Bits (BKey I)) (a : JKey I → Bijections)
    (fin : {k | a k ≠ ⊥}.Finite) : ∃ p, qBase p = b ∧ qRow p = a := by
  let S : Set (Fact I) := {x | match x with
    | .inl z => z ∈ b.data
    | .inr (k,z) => z ∈ (a k).data}
  have fs : S.Finite := by
    have H : (⋃ k ∈ {k | a k ≠ ⊥}, (fun z => (Sum.inr (k,z) : Fact I)) '' (a k).data).Finite :=
      fin.biUnion fun k _ => (a k).fin.image _
    apply ((b.fin.image Sum.inl).union H).subset
    rintro (z|⟨k,z⟩) m
    · exact Or.inl ⟨z,m,rfl⟩
    · have l : z ∈ (a k).data := m
      have ne : a k ≠ ⊥ := fun e => (show z ∉ (⊥ : Bijections).data from notMem_empty _) (e ▸ l)
      exact Or.inr (mem_iUnion₂.mpr ⟨k,ne,z,l,rfl⟩)
  have ok : ∀ {x}, x ∈ S → ∀ {y}, y ∈ S → Fits x y := by
    rintro (⟨k,d⟩|⟨k,u,v⟩) m (⟨j,c⟩|⟨j,x,y⟩) n
    · exact b.fits (a := (k,d)) m (b := (j,c)) n
    · trivial
    · trivial
    · rintro rfl
      exact (a k).fits (a := (u,v)) m (b := (x,y)) n
  exact ⟨⟨S,fs,ok⟩,FiniteData.ext rfl,funext fun _ => FiniteData.ext rfl⟩

def original (I : Type 1) : Decomp (BKey I) (JKey I) (Q I) Bijections :=
  ⟨qBase,qRow,qFinite,qOrder,qMake⟩


variable {K J : Type 1}

/-- K separate bits and one binary sequence for each member of J. -/
abbrev Binary (K J : Type 1) := Bits (K ⊕ J × ℕ)

def bBase (p : Binary K J) : Bits K where
  data := {z | (Sum.inl z.1,z.2) ∈ p.data}
  fin := p.fin.preimage (f := fun z : K × Bool => (Sum.inl z.1,z.2)) (by
    rintro ⟨i,b⟩ _ ⟨j,c⟩ _ e
    simpa using e)
  fits := by
    rintro ⟨i,d⟩ h ⟨j,c⟩ m k
    exact p.fits h m (congrArg Sum.inl k)

def bRow (p : Binary K J) (k : J) : Bits ℕ where
  data := {z | (Sum.inr (k,z.1),z.2) ∈ p.data}
  fin := p.fin.preimage (f := fun z : ℕ × Bool => (Sum.inr (k,z.1),z.2)) (by
    rintro ⟨i,b⟩ _ ⟨j,c⟩ _ e
    simpa using e)
  fits := by
    rintro ⟨i,d⟩ h ⟨j,c⟩ m e
    exact p.fits h m (congrArg (fun n => Sum.inr (k,n)) e)

theorem bFinite (p : Binary K J) : {k | bRow p k ≠ ⊥}.Finite := by
  have fs : (Sum.inr ⁻¹' (Prod.fst '' p.data)).Finite :=
    (p.fin.image _).preimage Sum.inr_injective.injOn
  apply (fs.image Prod.fst).subset
  intro k e
  by_contra h
  apply e
  apply FiniteData.ext
  exact eq_empty_of_forall_notMem fun z hz =>
    h ⟨(k,z.1),⟨(Sum.inr (k,z.1),z.2),hz,rfl⟩,rfl⟩

theorem bOrder (p q : Binary K J) :
    p ≤ q ↔ bBase p ≤ bBase q ∧ ∀ k, bRow p k ≤ bRow q k := by
  constructor
  · intro h
    exact ⟨fun _ a => h a,fun _ _ a => h a⟩
  · rintro ⟨h,k⟩ ⟨(i|⟨j,n⟩),c⟩ m
    · exact @h (i,c) m
    · exact @k j (n,c) m

theorem bMake (b : Bits K) (a : J → Bits ℕ)
    (fin : {k | a k ≠ ⊥}.Finite) : ∃ p, bBase p = b ∧ bRow p = a := by
  let S : Set ((K ⊕ J × ℕ) × Bool) := {x | match x.1 with
    | .inl i => (i,x.2) ∈ b.data
    | .inr (k,n) => (n,x.2) ∈ (a k).data}
  have fs : S.Finite := by
    let l := fun z : K × Bool => ((Sum.inl z.1 : K ⊕ J × ℕ),z.2)
    let r := fun k (z : ℕ × Bool) => ((Sum.inr (k,z.1) : K ⊕ J × ℕ),z.2)
    have H : (⋃ k ∈ {k | a k ≠ ⊥}, r k '' (a k).data).Finite :=
      fin.biUnion fun k _ => (a k).fin.image _
    apply ((b.fin.image l).union H).subset
    rintro ⟨(i|⟨k,n⟩),c⟩ m
    · exact Or.inl ⟨(i,c),m,rfl⟩
    · have t : (n,c) ∈ (a k).data := m
      have ne : a k ≠ ⊥ := fun e =>
        (show (n,c) ∉ (⊥ : Bits ℕ).data from notMem_empty _) (e ▸ t)
      exact Or.inr (mem_iUnion₂.mpr ⟨k,ne,(n,c),t,rfl⟩)
  have ok : ∀ {x}, x ∈ S → ∀ {y}, y ∈ S → Agree x y := by
    rintro ⟨i,c⟩ h ⟨j,d⟩ m (e : i = j)
    subst j
    rcases i with i|⟨k,n⟩
    · exact b.fits (a := (i,c)) h (b := (i,d)) m rfl
    · exact (a k).fits (a := (n,c)) h (b := (n,d)) m rfl
  exact ⟨⟨S,fs,ok⟩,FiniteData.ext rfl,funext fun _ => FiniteData.ext rfl⟩

def binary (K J : Type 1) : Decomp K J (Binary K J) (Bits ℕ) :=
  ⟨bBase,bRow,bFinite,bOrder,bMake⟩

theorem product_iso (I : Type 1) :
    DenseIso (Q I) (Binary (BKey I) (JKey I)) := by
  obtain ⟨⟨f,cf⟩,⟨g,cg⟩⟩ := factors
  exact dense_iso (original I) (binary _ _) cf cg

end TT.Tree
