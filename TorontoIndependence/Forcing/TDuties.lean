import TorontoIndependence.Forcing.TCardinal

/-!
# A set of dense requirements

"DenseAbove" and "Hits G" below are two ways of quantifying over
exactly the same requirements. A book P keeps only the chosen ground
pairs (listing, move). We deliberately do not quantify over all
listings when meeting requirements in an extension.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoNames TorontoInitial Cardinal
namespace TT
variable {I : Type 1}

abbrev Book (I : Type 1) := Set (Listing I × Move I)

def DenseAbove (E : Q I → Prop) := ∀ p, ∃ q ≥ p, E q
def Hits (G : Set (Q I)) (E : Q I → Prop) := ∃ q ∈ G, E q

def Outgoing (A : Listing I) (g : Move I) (a : Rk) (q : Q I) :=
  Blocked A q ∨ ∃ b, Yes A b q ∧ Holds q (fun s => g s (root a)) (root b)

def Incoming (A : Listing I) (g : Move I) (b : Rk) (q : Q I) :=
  Blocked A q ∨ (∀ r ≥ q, ¬ Yes A b r) ∨
    ∃ a, Holds q (fun s => (g s).symm (root b)) (root a)

structure Duties (B : Set (Test I)) (P : Book I) (H : (Q I → Prop) → Prop) : Prop where
  reads : ∀ t ∈ B, ∀ a, H fun q => FixedAt q (fun s => t s (root a))
  separates : ∀ a b, a ≠ b → H fun q => ∃ t ∈ B,
    Above q (fun s => t s (root a) ≠ t s (root b))
  accumulates : ∀ F ⊆ B, F.Finite → H fun q => ∃ a < firstLimit,
    Above q (fun s => Cell F s (root a) (root firstLimit))
  preimages : ∀ A g, (A,g) ∈ P → ∀ t ∈ B, pull g t ∈ B
  images : ∀ A g, (A,g) ∈ P → ∀ t ∈ B, pull (inv g) t ∈ B
  forward : ∀ A g, (A,g) ∈ P → ∀ a, H (Outgoing A g a)
  backward : ∀ A g, (A,g) ∈ P → ∀ b, H (Incoming A g b)

theorem split_listing (A : Listing I) (p : Q I) :
    UnboundedAt A p ∨ ∃ q ≥ p, Blocked A q := by
  by_cases h : UnboundedAt A p
  · exact .inl h
  unfold UnboundedAt at h
  push Not at h
  obtain ⟨q,pq,e⟩ := h
  exact .inr ⟨q,pq,e⟩

variable {A : Listing I} {g : Move I} {B : Set (Test I)}

theorem Represents.outgoing (h : Represents A g) (a : Rk) : DenseAbove (Outgoing A g a) := by
  intro p
  rcases split_listing A p with yes|⟨q,pq,no⟩
  · obtain ⟨q,pq,hit⟩ := h.forward p yes p le_rfl a
    exact ⟨q,pq,.inr hit⟩
  · exact ⟨q,pq,.inl no⟩

theorem Represents.incoming (h : Represents A g) (b : Rk) : DenseAbove (Incoming A g b) := by
  intro p
  rcases split_listing A p with yes|⟨q,pq,no⟩
  · by_cases e : ∃ q ≥ p, Yes A b q
    · obtain ⟨q,pq,hit⟩ := e
      obtain ⟨r,qr,act⟩ := h.backward p yes q pq b hit
      exact ⟨r,pq.trans qr,.inr (.inr act)⟩
    · push Not at e
      exact ⟨p,le_rfl,.inr (.inl e)⟩
  · exact ⟨q,pq,.inl no⟩

/-- Restrict the family of permutations to one per listing. -/
theorem Certificate.book (h : Certificate B) :
    ∃ P : Book I, (∀ A, ∃ g, (A,g) ∈ P) ∧ Duties B P DenseAbove := by
  choose u hu hr using h.all_names
  let P : Book I := {z | z.2 = u z.1}
  refine ⟨P,fun A => ⟨u A,rfl⟩,⟨fun t ht a => h.reads t ht (root a),
    h.separates,?_,?_,?_,?_,?_⟩⟩
  · intro F inc fin p
    obtain ⟨q,pq,a,lt,_,e⟩ := h.accumulates p F inc fin ∅ finite_empty
    exact ⟨q,pq,a,lt,e⟩
  · rintro A _ (rfl : _ = u A)
    exact (hu A).preimages
  · rintro A _ (rfl : _ = u A)
    exact (hu A).images
  · rintro A _ (rfl : _ = u A)
    exact (hr A).outgoing
  · rintro A _ (rfl : _ = u A)
    exact (hr A).incoming

/-- No generic objects occur in this theorem. -/
theorem ground_book :
    ∃ I : Type 1, #I = 2 ^ #Rk ∧ ∃ B : Set (Test I), ∃ P : Book I,
      (∀ A, ∃ g, (A,g) ∈ P) ∧ Duties B P DenseAbove := by
  obtain ⟨I,sz,B,h⟩ := ground
  exact ⟨I,sz,B,h.book⟩

end TT
