import TorontoIndependence.Forcing.TTopology

/-!
# Reading a directed family of conditions

Stable equalities hold simultaneously on a common stronger member.
Only directedness and hits of the displayed requirements will be used,
including for permutation values.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoNames TorontoInitial Cardinal
namespace TT

variable {I : Type 1} {G : Set (Q I)} {B : Set (Test I)} {P : Book I}

def Know (G : Set (Q I)) (E : Q I → Prop) := ∃ q ∈ G, Above q E

def Named (G : Set (Q I)) (A : Listing I) : Set Rk := {a | ∃ p ∈ G, Yes A a p}

def Exhausts (G : Set (Q I)) (P : Book I) :=
  ∀ A : Set Rk, #A = #Rk → ∃ L g, (L,g) ∈ P ∧ Named G L = A

open Classical in
noncomputable def answer (G : Set (Q I)) (f : Q I → Bool) :=
  decide (Know G fun p => f p = true)

noncomputable def table (G : Set (Q I)) (B : Set (Test I)) (a : Rk) (t : B) :=
  answer G (fun p => t.val p (root a))

variable {E F : Q I → Prop}

theorem Know.together (h : Know G E) (k : Know G F) (dir : DirectedOn (· ≤ ·) G) :
    Know G (fun p => E p ∧ F p) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,f⟩ := k
  obtain ⟨r,hr,pr,qr⟩ := dir p hp q hq
  exact ⟨r,hr,fun s rs => ⟨e s (pr.trans rs),f s (qr.trans rs)⟩⟩

theorem Know.apply {Z : Prop} (h : Know G E) (i : ∀ p, E p → Z) : Z := by
  obtain ⟨q,_,hq⟩ := h
  exact i q hq.now

theorem Know.imp (h : Know G E) (i : ∀ p, E p → F p) : Know G F := by
  obtain ⟨q,hq,k⟩ := h
  exact ⟨q,hq,fun s qs => i s (k s qs)⟩

theorem read_answer (f : Q I → Bool)
    (h : Hits G fun p => FixedAt p f) : Know G fun p => f p = answer G f := by
  classical
  obtain ⟨p,hp,e⟩ := h
  have known : Know G (fun q => f q = f p) := ⟨p,hp,e⟩
  by_cases hit : Know G (fun q => f q = true)
  · simp [answer,hit]
  · have no : f p = false := Bool.eq_false_iff.mpr (fun yes => hit (yes ▸ known))
    simpa [answer,hit,no] using known

theorem Duties.evaluation (h : Duties B P (Hits G))
    (a : Rk) (t : B) : Know G (fun p => t.val p (root a) = table G B a t) :=
  read_answer _ (h.reads _ t.property a)

theorem Duties.inj (h : Duties B P (Hits G)) (dir : DirectedOn (· ≤ ·) G) :
    Injective (table G B) := by
  intro a b eq
  by_contra ne
  obtain ⟨p,hp,t,ht,k⟩ := h.separates a b ne
  let i : B := ⟨t,ht⟩
  have e : Know G (fun q => t q (root a) ≠ t q (root b)) := ⟨p,hp,k⟩
  have v := (h.evaluation a i).together (h.evaluation b i) dir
  apply (e.together v dir).apply
  exact fun _ s => s.1 (s.2.1.trans ((congrFun eq i).trans s.2.2.symm))

theorem Duties.limit (h : Duties B P (Hits G)) (dir : DirectedOn (· ≤ ·) G)
    (F : Set B) (fin : F.Finite) :
    ∃ a < firstLimit, ∀ i ∈ F, table G B a i = table G B firstLimit i := by
  have sub : Subtype.val '' F ⊆ B := by
    rintro _ ⟨t,_,rfl⟩
    exact t.property
  obtain ⟨p,hp,a,lt,c⟩ := h.accumulates _ sub (fin.image _)
  refine ⟨a,lt,fun i hi => ?_⟩
  have e : Know G (fun q => i.val q (root a) = i.val q (root firstLimit)) :=
    ⟨p,hp,fun q pq => c q pq _ (mem_image_of_mem _ hi)⟩
  have v := (h.evaluation a i).together (h.evaluation firstLimit i) dir
  apply (e.together v dir).apply
  exact fun _ s => s.2.1.symm.trans (s.1.trans s.2.2)

theorem full_unbounded {A : Set Rk} (size : #A = #Rk) (b : Rk) : ∃ a ∈ A, b < a := by
  have big : ¬ A.Countable := by
    intro ct
    have h := lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr ct)
    rw [size,card_index] at h
    exact lt_irrefl _ h
  apply unbounded (r := id) big _ b
  intro v
  apply (countable_singleton v).mono
  exact fun x hx => hx.2

theorem unblocked {L : Listing I} (dir : DirectedOn (· ≤ ·) G)
    (size : #(Named G L) = #Rk) {p : Q I} (hp : p ∈ G) : ¬ Blocked L p := by
  rintro ⟨b,e⟩
  obtain ⟨a,⟨q,hq,y⟩,lt⟩ := full_unbounded size b
  obtain ⟨r,_,pr,qr⟩ := dir p hp q hq
  exact e a lt r pr (y.mono qr)

end TT
