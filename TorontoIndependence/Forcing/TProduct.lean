import TorontoIndependence.Forcing.TPoints

/-!
# The finite-support product

The order used here is inclusion of information. The initial bits,
the copy bits, and the independent countable block matchings are
allocated once. Restriction and amalgamation are literal finite operations.
-/
open Set Function TorontoRanks TorontoExtension TorontoThinning
namespace TT

abbrev Layer (I : Type 1) := Option (I × Bool)
abbrev Block (I : Type 1) := Code Rk I
abbrev BKey (I : Type 1) := (Rk × Rk) ⊕ (I × Pt I × ℕ)
abbrev JKey (I : Type 1) := I × Block I
abbrev Key (I : Type 1) := BKey I ⊕ JKey I
abbrev Fact (I : Type 1) := (BKey I × Bool) ⊕ (JKey I × ℕ × ℕ)

variable {I : Type 1}
def dye (i : I) : Layer I := some (i,false)
def jump (i : I) : Layer I := some (i,true)
def layers (S : Set I) : Set (Layer I) := {k | ∀ i b, k = some (i,b) → i ∈ S}

theorem first_layer (S : Set I) : none ∈ layers S := by
  intro i b he
  cases he

@[simp] theorem layer_mem {S : Set I} {i : I} {b : Bool} :
    some (i,b) ∈ layers S ↔ i ∈ S := by
  constructor
  · exact fun h => h i b rfl
  · intro hi j c he
    cases he
    exact hi

theorem layers_mono {S T : Set I} (inc : S ⊆ T) : layers S ⊆ layers T :=
  fun _ h i b e => inc (h i b e)

theorem layers_insert (S : Set I) (i : I) :
    layers (insert i S) = insert (jump i) (insert (dye i) (layers S)) := by
  ext k
  rcases k with _|⟨k,b⟩
  · simp [first_layer,jump,dye]
  · cases b <;> simp [jump,dye]

def key : Fact I → Key I
  | .inl (u,_) => .inl u
  | .inr (u,_) => .inr u

def layer : Fact I → Layer I
  | .inl (.inl _,_) => none
  | .inl (.inr (i,_),_) => dye i
  | .inr ((i,_),_) => jump i

def Fits : Fact I → Fact I → Prop
  | .inl (k,b), .inl (l,c) => k = l → b = c
  | .inr (k,i,j), .inr (l,m,n) => k = l → (i = m ↔ j = n)
  | _, _ => True

theorem Fits.symm {a b : Fact I} (h : Fits a b) : Fits b a := by
  rcases a with ⟨k,d⟩|⟨k,i,j⟩ <;> rcases b with ⟨l,c⟩|⟨l,m,n⟩ <;>
    simp only [Fits] at * <;> grind

theorem fits_of_key {a b : Fact I} (ne : key a ≠ key b) : Fits a b := by
  rcases a with ⟨k,d⟩|⟨k,i,j⟩ <;> rcases b with ⟨l,c⟩|⟨l,m,n⟩ <;>
    simp [key,Fits] at * <;> exact fun e => (ne e).elim

theorem layer_eq {a b : Fact I} (h : key a = key b) : layer a = layer b := by
  rcases a with ⟨k,d⟩|⟨k,i,j⟩ <;> rcases b with ⟨l,c⟩|⟨l,m,n⟩ <;>
    simp [key] at h <;> subst l
  · cases k <;> rfl
  · rfl

theorem fits_of_layer {a b : Fact I} (ne : layer a ≠ layer b) : Fits a b :=
  fits_of_key fun e => ne (layer_eq e)

@[ext] structure Q (I : Type 1) where
  facts : Set (Fact I)
  fin : facts.Finite
  fit : ∀ {a}, a ∈ facts → ∀ {b}, b ∈ facts → Fits a b

namespace Q

instance : PartialOrder (Q I) where
  le p q := p.facts ⊆ q.facts
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := Subset.trans h k
  le_antisymm _ _ h k := Q.ext (Subset.antisymm h k)

instance : OrderBot (Q I) where
  bot := ⟨∅,finite_empty,by simp⟩
  bot_le _ := empty_subset _

variable {D E : Set (Layer I)} {p q r s : Q I}

theorem inc (h : p ≤ q) : p.facts ⊆ q.facts := h

def Cmp (p q : Q I) := ∀ ⦃a⦄, a ∈ p.facts → ∀ ⦃b⦄, b ∈ q.facts → Fits a b

theorem Cmp.symm (h : Cmp p q) : Cmp q p := fun _ ha _ hb => (h hb ha).symm
theorem common (hp : p ≤ r) (hq : q ≤ r) : Cmp p q :=
  fun _ ha _ hb => r.fit (hp ha) (hq hb)

theorem Cmp.merge (h : Cmp p q) : ∃ r, p ≤ r ∧ q ≤ r ∧ r.facts = p.facts ∪ q.facts := by
  refine ⟨⟨_,p.fin.union q.fin,?_⟩,subset_union_left,subset_union_right,rfl⟩
  rintro a (ha|ha) b (hb|hb)
  · exact p.fit ha hb
  · exact h ha hb
  · exact h.symm ha hb
  · exact q.fit ha hb

def res (D : Set (Layer I)) (p : Q I) : Q I :=
  ⟨{a ∈ p.facts | layer a ∈ D},p.fin.sep _,fun {_} ha {_} hb => p.fit ha.1 hb.1⟩

def Over (D : Set (Layer I)) (p : Q I) : Prop := ∀ a ∈ p.facts, layer a ∈ D

theorem Over.mono (a : Over D p) (de : D ⊆ E) : Over E p :=
  fun u hu => de (a u hu)
theorem res_over (D : Set (Layer I)) (p : Q I) : Over D (res D p) := fun _ h => h.2
theorem Over.eq (a : Over D p) : res D p = p :=
  Q.ext (Subset.antisymm (fun _ h => h.1) fun u h => ⟨h,a u h⟩)
theorem res_le (D : Set (Layer I)) (p : Q I) : res D p ≤ p := fun _ h => h.1
theorem res_mono (D : Set (Layer I)) (h : p ≤ q) : res D p ≤ res D q :=
  fun _ he => ⟨h he.1,he.2⟩
theorem res_subset (inc : D ⊆ E) (p : Q I) : res D p ≤ res E p :=
  fun _ he => ⟨he.1,inc he.2⟩
theorem res_res (inc : D ⊆ E) (p : Q I) : res D (res E p) = res D p :=
  Q.ext (Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,inc h.2⟩,h.2⟩⟩)
theorem res_split (h : res D p ≤ q) (k : res Dᶜ p ≤ q) : p ≤ q := by
  intro a ha
  by_cases mem : layer a ∈ D
  · exact h ⟨ha,mem⟩
  · exact k ⟨ha,mem⟩

theorem Cmp.split (h : Cmp (res D p) (res D q)) (k : Cmp (res Dᶜ p) (res Dᶜ q)) :
    Cmp p q := by
  intro a ha b hb
  by_cases same : layer a = layer b
  · by_cases mem : layer a ∈ D
    · exact h (a := a) ⟨ha,mem⟩ (b := b) ⟨hb,same ▸ mem⟩
    · exact k (a := a) ⟨ha,mem⟩ (b := b) ⟨hb,same ▸ mem⟩
  · exact fits_of_layer same

theorem paste (D : Set (Layer I)) (p q : Q I) :
    ∃ r, res D r = res D p ∧ res Dᶜ r = res Dᶜ q := by
  have cmp : Cmp (res D p) (res Dᶜ q) := by
    intro a ha b hb
    exact fits_of_layer (fun he => hb.2 (he ▸ ha.2))
  obtain ⟨r,hp,hq,eq⟩ := cmp.merge
  refine ⟨r,le_antisymm ?_ (fun _ he => ⟨hp he,he.2⟩),
    le_antisymm ?_ (fun _ he => ⟨hq he,he.2⟩)⟩
  · intro a ha
    rcases (eq ▸ ha.1 : a ∈ (res D p).facts ∪ (res Dᶜ q).facts) with k|k
    · exact k
    · exact (k.2 ha.2).elim
  · intro a ha
    rcases (eq ▸ ha.1 : a ∈ (res D p).facts ∪ (res Dᶜ q).facts) with k|k
    · exact (ha.2 k.2).elim
    · exact k

theorem attach (h : res D p ≤ q) :
    ∃ r ≥ p, res D r = res D q ∧ res Dᶜ r = res Dᶜ p := by
  obtain ⟨r,e,f⟩ := paste D q p
  have u : res D p ≤ res D q := fun _ ha => ⟨h ha,ha.2⟩
  exact ⟨r,res_split (u.trans (e ▸ res_le D r : res D q ≤ r))
    (f ▸ res_le Dᶜ r : res Dᶜ p ≤ r),e,f⟩

theorem split_le (h : res D p ≤ res D q) (k : res Dᶜ p ≤ res Dᶜ q) :
    p ≤ q := res_split (h.trans (res_le _ _)) (k.trans (res_le _ _))

theorem keys_countable (k : Key I) : {a | key a = k}.Countable := by
  rcases k with k|k
  · apply (countable_range (fun v : Bool => (Sum.inl (k,v) : Fact I))).mono
    rintro (⟨j,v⟩|⟨j,v⟩) he <;> simp [key] at he
    exact ⟨v,by rw [he]⟩
  · apply (countable_range (fun v : ℕ × ℕ => (Sum.inr (k,v) : Fact I))).mono
    rintro (⟨j,v⟩|⟨j,v⟩) he <;> simp [key] at he
    exact ⟨v,by rw [he]⟩

theorem knaster (p : Rk → Q I) :
    ∃ g : Rk → Rk, StrictMono g ∧ ∀ a b, a < b → Cmp (p (g a)) (p (g b)) := by
  obtain ⟨g,up,same⟩ := thin_keys (fun a => (p a).facts) (fun _ => fin _) key keys_countable
  refine ⟨g,up,?_⟩
  intro a b ab x hx y hy
  by_cases eq : key x = key y
  · exact (p (g a)).fit hx (same _ _ ab x hx y hy eq).2
  · exact fits_of_key eq

end Q
end TT
