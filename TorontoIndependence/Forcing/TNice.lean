import TorontoIndependence.Forcing.TInterpret

/-!
# Reduction of arbitrary sets of positive conditions to listings

Rows may have any size and need not be closed under strengthening.
We use the upward closure for the information order and then choose
a maximal antichain in each row. The reduction is expressed by a
further family of dense requirements, one per row of each input.
-/
open Set Function TorontoRanks TT.Q TorontoNames
namespace TT
variable {I : Type 1}

theorem thin (S : Set (Q I)) :
    ∃ A ⊆ S, A.Countable ∧ ∀ p ∈ S, ∃ q ∈ A, Cmp p q := by
  let D : Set (Set (Q I)) := {A | A ⊆ S ∧ ∀ p ∈ A, ∀ q ∈ A, Cmp p q → p = q}
  have upper : ∀ c ⊆ D, IsChain (· ⊆ ·) c → ∃ A ∈ D, ∀ s ∈ c, s ⊆ A := by
    intro c inc hc
    refine ⟨⋃₀ c,⟨sUnion_subset fun s hs => (inc hs).1,?_⟩,fun _ hs => subset_sUnion_of_mem hs⟩
    intro p hp q hq
    obtain ⟨s,hs,ps⟩ := mem_sUnion.mp hp
    obtain ⟨t,ht,qt⟩ := mem_sUnion.mp hq
    obtain ⟨u,hu,su,tu⟩ := hc.directedOn s hs t ht
    exact (inc hu).2 p (su ps) q (tu qt)
  obtain ⟨A,maxA⟩ := zorn_subset D upper
  obtain ⟨inc,ac⟩ := maxA.prop
  refine ⟨A,inc,Q.ccc ac,?_⟩
  intro p ps
  by_contra! bad
  have u : insert p A ∈ D := by
    refine ⟨insert_subset ps inc,?_⟩
    rintro a (rfl|ha) b (e|hb) k
    · exact Eq.symm e
    · exact (bad _ hb k).elim
    · subst b
      exact (bad _ ha k.symm).elim
    · exact ac _ ha _ hb k
  have mem : p ∈ A := maxA.le_of_ge u (subset_insert _ _) (mem_insert _ _)
  exact bad p mem (common le_rfl le_rfl)

abbrev RowsAny (I : Type 1) := Rk → Set (Q I)
abbrev Registry (I : Type 1) := Set (RowsAny I × Listing I)

def Positive (U : RowsAny I) (a : Rk) (p : Q I) := ∃ u ≤ p, u ∈ U a
def Value (G : Set (Q I)) (U : RowsAny I) : Set Rk := {a | ∃ p ∈ G, Positive U a p}

def ReduceAt (U : RowsAny I) (A : Listing I) (a : Rk) (p : Q I) :=
  (Positive U a p ∧ Yes A a p) ∨
    (∀ q ≥ p, ¬ Positive U a q) ∧ (∀ q ≥ p, ¬ Yes A a q)

def Reduction (R : Registry I) (H : (Q I → Prop) → Prop) :=
  ∀ U A, (U,A) ∈ R → ∀ a, H (ReduceAt U A a)

variable {U : RowsAny I} {p q : Q I} {a : Rk}

theorem Positive.mono (h : Positive U a p) (pq : p ≤ q) : Positive U a q := by
  obtain ⟨u,up,m⟩ := h
  exact ⟨u,up.trans pq,m⟩

theorem nice (U : RowsAny I) : ∃ A : Listing I, ∀ a, DenseAbove (ReduceAt U A a) := by
  choose C sub ct action using fun a => thin {p | Positive U a p}
  obtain ⟨A,key⟩ := encode C ct
  refine ⟨A,?_⟩
  intro a p
  by_cases e : ∃ q ≥ p, Positive U a q
  · obtain ⟨q,pq,h⟩ := e
    obtain ⟨s,m,c⟩ := action a q h
    obtain ⟨r,qr,sr,_⟩ := c.merge
    exact ⟨r,pq.trans qr,.inl ⟨h.mono qr,s,sr,(key _ _).mpr m⟩⟩
  · push Not at e
    refine ⟨p,le_rfl,.inr ⟨e,?_⟩⟩
    rintro q pq ⟨s,sq,hit⟩
    have h : Positive U a s := sub a ((key _ _).mp hit)
    exact e q pq (h.mono sq)

theorem register :
    ∃ R : Registry I, (∀ U, ∃ A, (U,A) ∈ R) ∧ Reduction R DenseAbove := by
  choose f hf using nice (I := I)
  refine ⟨{z | z.2 = f z.1},fun U => ⟨f U,rfl⟩,?_⟩
  rintro U _ (rfl : _ = f U)
  exact hf U


variable {G : Set (Q I)} {R : Registry I} {A : Listing I}

theorem Reduction.eq (h : Reduction R (Hits G)) (dir : DirectedOn (· ≤ ·) G)
    (m : (U,A) ∈ R) : Value G U = Named G A := by
  ext a
  obtain ⟨p,hp,e⟩ := h _ _ m a
  rcases e with ⟨pos,hit⟩|⟨neg,no⟩
  · exact ⟨fun _ => ⟨p,hp,hit⟩,fun _ => ⟨p,hp,pos⟩⟩
  constructor
  · rintro ⟨q,hq,g⟩
    obtain ⟨r,_,pr,qr⟩ := dir p hp q hq
    exact (neg r pr (g.mono qr)).elim
  · rintro ⟨q,hq,g⟩
    obtain ⟨r,_,pr,qr⟩ := dir p hp q hq
    exact (no r pr (g.mono qr)).elim

/-- The usual name for a subset can use the conditions forcing
membership, with no restriction on the cardinality of a row. -/
def HasNames (G : Set (Q I)) (R : Registry I) :=
  ∀ S : Set Rk, ∃ U A, (U,A) ∈ R ∧ Value G U = S

structure Requirements (B : Set (Test I)) (P : Book I) (R : Registry I)
    (H : (Q I → Prop) → Prop) : Prop where
  duties : Duties B P H
  reduction : Reduction R H
  used : ∀ U A, (U,A) ∈ R → ∃ g, (A,g) ∈ P

open Cardinal Toronto

/-- The ground-model end of the forcing argument, including the thinning
of arbitrary membership names. Only this end quantifies over all inputs. -/
theorem prepare :
    ∃ I : Type 1, #I = 2 ^ #Rk ∧ ∃ B : Set (Test I), ∃ P : Book I, ∃ R : Registry I,
      (∀ U, ∃ A, (U,A) ∈ R) ∧ Requirements B P R DenseAbove := by
  obtain ⟨I,sz,B,P,all,jobs⟩ := ground_book
  obtain ⟨R,raw,reduction⟩ := register (I := I)
  exact ⟨I,sz,B,P,R,raw,jobs,reduction,fun _ A _ => all A⟩

variable {B : Set (Test I)} {P : Book I}

theorem Requirements.all (h : Requirements B P R (Hits G)) (dir : DirectedOn (· ≤ ·) G)
    (truth : HasNames G R) : Exhausts G P := by
  intro S _
  obtain ⟨U,A,m,e⟩ := truth S
  obtain ⟨g,mem⟩ := h.used _ _ m
  exact ⟨A,g,mem,(h.reduction.eq dir m).symm.trans e⟩

/-- The extension end, for the same parameters B, P and R. The usual
truth lemma supplies HasNames using the ground membership rows. -/
theorem evaluate (dir : DirectedOn (· ≤ ·) G) (h : Requirements B P R (Hits G))
    (truth : HasNames G R) :
    ∃ _ : TopologicalSpace Rk, T2Space Rk ∧ Nonempty (TorontoSpace Rk) ∧
      ¬ DiscreteTopology Rk :=
  interpret dir h.duties (h.all dir truth)

end TT
