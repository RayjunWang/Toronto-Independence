import TorontoIndependence.Forcing.TSchedule

/-!
# The finite-condition certificate

All clauses below quantify only over ordinary objects of the ground
model. In particular all names are covered, even when the cone forcing
unboundedness is not the weakest condition. The topology can be read
using all the listed tests and both signs.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoNames TorontoInitial

namespace TT
variable {I : Type 1}

/-- A permutation on the ambient set with both directions decided
densely. Precomposing any test by it or its inverse is again a test. -/
structure Automorphism (B : Set (Test I)) (g : Move I) : Prop where
  direct : ∀ x, Settles fun p => g p x
  inverse : ∀ x, Settles fun p => (g p).symm x
  preimages : ∀ t ∈ B, pull g t ∈ B
  images : ∀ t ∈ B, pull (inv g) t ∈ B

/-- Dense evidence that a single permutation takes the genuine points
onto exactly the named subset, on every cone where it is unbounded. -/
structure Represents (A : Listing I) (g : Move I) : Prop where
  forward : ∀ p, UnboundedAt A p → ∀ q ≥ p, ∀ a,
    ∃ r ≥ q, ∃ b, Yes A b r ∧ Holds r (fun s => g s (root a)) (root b)
  backward : ∀ p, UnboundedAt A p → ∀ q ≥ p, ∀ b, Yes A b q →
    ∃ r ≥ q, ∃ a, Holds r (fun s => (g s).symm (root b)) (root a)

/-- A directly specified list of requirements on Boolean names.
The tests separate any two different actual points. A finite
family can always be made to agree at omega and at some n below
omega. The last clause has no topology or homeomorphism hypothesis. -/
structure Certificate (B : Set (Test I)) : Prop where
  reads : ∀ t ∈ B, ∀ x, Settles fun p => t p x
  separates : ∀ a b, a ≠ b → ∀ p, ∃ q ≥ p, ∃ t ∈ B,
    Above q (fun s => t s (root a) ≠ t s (root b))
  accumulates : ∀ p, ∀ F ⊆ B, F.Finite → ∀ L : Set Rk, L.Finite →
    ∃ q ≥ p, ∃ a < firstLimit, a ∉ L ∧
      Above q (fun s => Cell F s (root a) (root firstLimit))
  powers : ∀ (J : Type) [Finite J] (p : Rk → Q I) (x : Rk → J → Rk)
    (F : Rk → Set (Test I)), (∀ a, (F a).Finite) → (∀ a, F a ⊆ B) →
      ∃ a b, a < b ∧ ∃ r, p a ≤ r ∧ p b ≤ r ∧
        Above r (fun s => ∀ j, Cell (F b) s (root (x a j)) (root (x b j)))
  all_names : ∀ A : Listing I, ∃ g, Automorphism B g ∧ Represents A g

theorem carries_name {D : Set (Layer I)} {A : Listing I} {g : Move I}
    (old : Old D A) (hit : Carries g (normalized D A)) : Represents A g := by
  constructor
  · intro p unb q pq a
    obtain ⟨r,qr,b,map,yes⟩ := hit.into q a
    exact ⟨r,qr,b,norm_exact unb (pq.trans qr) yes.now,map⟩
  · intro p _ q _ b yes
    exact hit.back q b (old.keep yes)

variable [LinearOrder I] [WellFoundedLT I] [Nonempty I]

/-- Assembly of the two steps, all the limits, and the allocation
of names. Cardinal estimates supplying room and size are separate. -/
theorem assemble (room : Room I) (size : Size I (Q I)) :
    ∃ B : Set (Test I), Certificate B := by
  obtain ⟨Y,large,all⟩ := schedule size
  obtain ⟨V,done⟩ := build room (Start.space I) Y large
  have hist := history (S := univ) (Start.space I)
    (fun _ _ _ _ => mem_univ _) (fun i _ => done i)
  have h := hist.joined
  let T := joinStages (Start.initial I) V univ
  refine ⟨T.tests,⟨fun _ ht x => ((h.cl ht).reads x).stable,?_,?_,?_,?_⟩⟩
  · intro a b ne p
    exact h.sep _ _ (on_root _ _) (on_root _ _) (fun e => ne (root_inj e)) p
  · intro p F inc fin L fl
    have ap : Approx T ⊥ (Start.finiteRoots I) (fun _ => root firstLimit) (fun _ _ => True) := by
      apply hist.transport (D := ∅) (fun _ e => e.elim) (empty_subset _) Unit _
        (Start.available I) (fun _ => root firstLimit) (fun _ => on_root _ _)
        (fun _ _ => True) (fun _ _ _ _ _ _ => rfl)
      rw [join_empty,show cut ∅ ∘ (fun _ : Unit => root (I := I) firstLimit) =
        (fun _ => root firstLimit) by funext; exact cut_root _ _]
      exact Start.approx I
    obtain ⟨d,⟨_,a,lt,e⟩,q,pq,_,hit,avoid,_⟩ :=
      ap p bot_le F inc fin ∅ (empty_subset _) finite_empty _ (fl.image root)
    refine ⟨q,pq,a,lt,fun l => avoid () ⟨a,l,e.symm⟩,?_⟩
    intro v qv
    exact e ▸ hit v qv ()
  · intro J _ p x F ff inc
    exact h.hs J p (fun a j => root (x a j)) F ff inc
  · intro A
    obtain ⟨i,old,eq⟩ := all A
    obtain ⟨g,mem,hit⟩ := (done i).carries
    have hg : g ∈ T.moves := Or.inr ⟨i,mem_univ _,mem⟩
    have hi := h.group.rev hg
    rw [eq] at hit
    exact ⟨g,⟨fun x => ((h.act hg).moves x).stable,fun x => ((h.act hi).moves x).stable,
      fun _ ht => h.closed hg ht,fun _ ht => h.closed hi ht⟩,carries_name old hit⟩

end TT
