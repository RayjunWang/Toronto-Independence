import TorontoIndependence.Forcing.TCompare

/-!
# Stages, finite approximation and transport

All maps and tests act on the same set of possible points. The indices
in S are active. Tests ignore all other labels, and transformations
commute with restriction and preserve every inactive label.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT

variable {I : Type 1} {J : Type}
variable {A B T : Scene I} {S N W : Set I} {D E : Set (Layer I)}
variable {p q : Q I} {x y : Pt I} {u v : Move I} {t : Test I}

def unitMove (I : Type 1) : Move I := fun _ => Equiv.refl _
def inv (h : Move I) : Move I := fun p => (h p).symm
def thenDo (h g : Move I) : Move I := fun p => (h p).trans (g p)
def pull (h : Move I) (v : Test I) : Test I := fun p x => v p (h p x)

structure GroupLaws (H : Set (Move I)) : Prop where
  one : unitMove I ∈ H
  rev : ∀ ⦃g⦄, g ∈ H → inv g ∈ H
  mul : ∀ ⦃g h⦄, g ∈ H → h ∈ H → thenDo g h ∈ H

structure Admissible (S : Set I) (D : Set (Layer I)) (u : Move I) : Prop where
  acts : ∀ p, Acts S (u p)
  moves : ∀ x, Name D fun p => u p x

theorem Admissible.id (S : Set I) (D : Set (Layer I)) : Admissible S D (unitMove I) :=
  ⟨fun _ => Acts.id _,fun _ => Name.const _ _⟩

theorem Admissible.mono (h : Admissible S D u) (sn : S ⊆ N) (de : D ⊆ E) :
    Admissible N E u :=
  ⟨fun p => (h.acts p).mono sn,fun x => (h.moves x).mono de⟩

theorem Admissible.trans (h : Admissible S D u) (k : Admissible S D v) :
    Admissible S D (thenDo u v) :=
  ⟨fun p => (h.acts p).trans (k.acts p),fun x =>
    (h.moves x).bind (g := fun p y => v p y) k.moves⟩

structure Clopen (S : Set I) (D : Set (Layer I)) (t : Test I) : Prop where
  crop : ∀ p x, t p (cut S x) = t p x
  reads : ∀ x, Name D (fun p => t p x)

theorem Clopen.mono (h : Clopen S D t) (sn : S ⊆ N) (de : D ⊆ E) :
    Clopen N E t :=
  ⟨fun p x => by rw [← h.crop p (cut N x),cut_cut sn,h.crop],
   fun x => (h.reads x).mono de⟩
theorem Clopen.comp (h : Clopen S D t) (k : Admissible S D u) :
    Clopen S D (pull u t) := by
  refine ⟨fun p x => ?_, fun x => (k.moves x).bind (g := t) h.reads⟩
  change t p (u p (cut S x)) = _
  rw [← (k.acts p).crop, h.crop]
  rfl

structure Space (S : Set I) (D : Set (Layer I)) (T : Scene I) : Prop where
  cl : ∀ ⦃t⦄, t ∈ T.tests → Clopen S D t
  act : ∀ ⦃u⦄, u ∈ T.moves → Admissible S D u
  group : GroupLaws T.moves
  closed : ∀ ⦃u t⦄, u ∈ T.moves → t ∈ T.tests → pull u t ∈ T.tests
  sep : ∀ x y, On S x → On S y → x ≠ y →
    ∀ p, ∃ q ≥ p, ∃ t ∈ T.tests, Above q (fun r => t r x ≠ t r y)
  tri : ∀ a, ∃ t ∈ T.tests, ∀ p x,
    (x.ord = a → t p x = true) ∧ (t p x = true → x.ord ≤ a)
  hs : Powers T

theorem Space.obs (h : Space S D T) {F : Set (Test I)} (inc : F ⊆ T.tests) (x y : Pt I) :
    Uses D (fun r => Cell F r x y) := by
  intro p
  dsimp only [Cell]
  apply propext
  have e : ∀ t ∈ F, ∀ z, t (res D p) z = t p z :=
    fun _ ht z => ((h.cl (inc ht)).reads z).uses p
  exact ⟨fun a t ht => (e t ht x).symm.trans ((a _ ht).trans (e t ht y)),
    fun a t ht => (e t ht x).trans ((a _ ht).trans (e t ht y).symm)⟩

theorem Space.lower (h : Space S D T) {F : Set (Test I)} (inc : F ⊆ T.tests)
    {a b : Tuple I J} (hit : Close F p a b) : Close F (res D p) a b :=
  fun r e j => (h.obs inc _ _).force (p := p) (fun v l => hit v l j) r e

theorem Space.distinguish (h : Space S D T) {Z : Set (Pt I)} (fz : Z.Finite)
    (iz : ∀ x ∈ Z, On S x) (p : Q I) : ∃ q ≥ p, ∃ F ⊆ T.tests, F.Finite ∧
      ∀ r ≥ q, ∀ x ∈ Z, ∀ y ∈ Z, Cell F r x y → x = y := by
  classical
  let P := fun a : Pt I × Pt I => fun q : Q I =>
    a.1 ≠ a.2 → ∃ t ∈ T.tests, Above q (fun r => t r a.1 ≠ t r a.2)
  have step : ∀ a ∈ Z ×ˢ Z, ∀ p : Q I, ∃ q ≥ p, P a q := by
    intro a ha s
    by_cases ne : a.1 ≠ a.2
    · obtain ⟨r,sr,ex⟩ := h.sep _ _ (iz _ ha.1) (iz _ ha.2) ne s
      exact ⟨r,sr,fun _ => ex⟩
    · exact ⟨s,le_rfl,fun e => (ne e).elim⟩
  have mono : ∀ a ∈ Z ×ˢ Z, ∀ p q, p ≤ q → P a p → P a q := by
    intro a _ s r sr v ne
    obtain ⟨t,ht,ok⟩ := v ne
    exact ⟨t,ht,ok.mono sr⟩
  obtain ⟨q,pq,all⟩ := finite_step (fz.prod fz) step mono p
  let L := {a ∈ Z ×ˢ Z | a.1 ≠ a.2}
  have fk : L.Finite := (fz.prod fz).sep _
  have := fk.to_subtype
  choose f hf hv using (fun a : L => all a a.2.1 a.2.2)
  refine ⟨q,pq,range f,range_subset_iff.mpr hf,finite_range _,?_⟩
  intro r qr x hx y hy hit
  by_contra ne
  let a : L := ⟨(x,y),⟨hx,hy⟩,ne⟩
  exact hv a r qr (hit _ (mem_range_self a))

def Approx (T : Scene I) (p : Q I) (R : Set (Sample I J))
    (z : Tuple I J) (E : J → J → Prop) :=
  ∀ q ≥ p, ∀ F ⊆ T.tests, F.Finite → ∀ K ⊆ T.moves, K.Finite →
    ∀ L : Set (Pt I), L.Finite →
      ∃ d ∈ R, ∃ r ≥ q, d.1 ≤ r ∧ Close F r d.2 z ∧ (∀ j, d.2 j ∉ L) ∧
        ∀ s ≥ r, ∀ i j, ¬ E i j → ∀ h ∈ K, h s (d.2 i) ≠ d.2 j

def Available (S : Set I) (D : Set (Layer I)) (R : Set (Sample I J)) :=
  ∀ d ∈ R, Over D d.1 ∧ ∀ j, On S (d.2 j)

def Lifts (S N : Set I) (z : Tuple I J) (E : J → J → Prop) :=
  ∀ i j, E i j → ∀ k ∈ N, k ∉ S → (z i).lab k = (z j).lab k

def Transports (S : Set I) (D : Set (Layer I)) (A : Scene I) (N : Set I) (B : Scene I) :=
  ∀ (J : Type) [Finite J], ∀ (R : Set (Sample I J)), Available S D R →
    ∀ (z : Tuple I J), (∀ j, On N (z j)) → ∀ E : J → J → Prop, Lifts S N z E →
    ∀ p, Approx A p R (cut S ∘ z) E → Approx B p R z E

theorem Transports.id (S : Set I) (D : Set (Layer I)) (A : Scene I) :
    Transports S D A S A := by
  intro J _ R _ z hz _ _ p ap
  rwa [show cut S ∘ z = z by funext i; exact cut_eq (hz i)] at ap

theorem Transports.trans {C : Scene I} (t : Transports S D A N B)
    (u : Transports N E B W C) (sn : S ⊆ N) (nw : N ⊆ W) (de : D ⊆ E) :
    Transports S D A W C := by
  intro J _ R av z hz c lift p ap
  apply u J R (fun d h => ⟨(av _ h).1.mono de,fun j => ((av _ h).2 j).mono sn⟩) z hz c
    (fun i j e k hk ne => lift i j e k hk fun h => ne (sn h)) p
  apply t J R av (cut N ∘ z) (fun _ => on_cut _ _) c _ p
  · rwa [show cut S ∘ cut N ∘ z = cut S ∘ z by funext j; exact cut_cut sn _]
  · intro i j e k hk ne
    simp only [comp_apply,cut_in hk]
    exact lift i j e k (nw hk) ne

end TT
