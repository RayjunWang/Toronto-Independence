import TorontoIndependence.Forcing.TClopen

/-!
# Comparison requirements for arbitrary names of sequences

Each term is a tuple of ordinals and a finite set of ground tests.
Either some particular term is impossible above the current condition,
or two terms can be made to agree on the later tests.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT
variable {I : Type 1}

abbrev Row (B : Set (Test I)) (n : ℕ) := (Fin n → Rk) × Finset B
abbrev RowName (B : Set (Test I)) (n : ℕ) := Rk → Row B n → Set (Q I)
abbrev Series (B : Set (Test I)) := ∀ n, Set (RowName B n)

variable {B : Set (Test I)} {n : ℕ} {G : Set (Q I)} {P : Book I} {S : Series B}

def Gives (W : RowName B n) (a : Rk) (z : Row B n) (p : Q I) :=
  ∃ u ≤ p, u ∈ W a z

def CompareAt (W : RowName B n) (p : Q I) :=
  (∃ a, ∀ q ≥ p, ∀ z, ¬ Gives W a z q) ∨
    ∃ a c, a < c ∧ ∃ y z, Gives W a y p ∧ Gives W c z p ∧
      Above p (fun q => ∀ j, ∀ i ∈ z.2, i.val q (root (y.1 j)) = i.val q (root (z.1 j)))

def Comparisons (S : Series B) (H : (Q I → Prop) → Prop) :=
  ∀ n, ∀ W ∈ S n, H (CompareAt W)

/-- Evaluation of the graph of a sequence by membership. -/
def HasSeries (G : Set (Q I)) (S : Series B) :=
  ∀ n, ∀ x : Rk → Row B n, ∃ W ∈ S n, ∀ a z, (∃ p ∈ G, Gives W a z p) ↔ z = x a

theorem Gives.mono {W : RowName B n} {a : Rk} {z : Row B n} {p q : Q I}
    (h : Gives W a z p) (pq : p ≤ q) : Gives W a z q := by
  obtain ⟨u,up,m⟩ := h
  exact ⟨u,up.trans pq,m⟩

theorem Certificate.comparisons (h : Certificate B) (S : Series B) :
    Comparisons S DenseAbove := by
  intro n W _ p
  by_cases e : ∃ a, ∀ q ≥ p, ∀ z, ¬ Gives W a z q
  · exact ⟨p,le_rfl,.inl e⟩
  push Not at e
  choose q pq x hit using e
  let F := fun a => (Subtype.val : B → Test I) '' ((x a).2 : Set B)
  have fin : ∀ a, (F a).Finite := fun a => (x a).2.finite_toSet.image _
  have sub : ∀ a, F a ⊆ B := by
    rintro a _ ⟨t,_,rfl⟩
    exact t.property
  obtain ⟨a,c,lt,r,ar,cr,k⟩ := h.powers _ q (fun a => (x a).1) F fin sub
  refine ⟨r,(pq a).trans ar,.inr ⟨a,c,lt,x a,x c,(hit a).mono ar,(hit c).mono cr,?_⟩⟩
  exact fun s rs j i hi => k s rs j _ ⟨i,hi,rfl⟩

theorem Duties.compare (h : Duties B P (Hits G)) (dir : DirectedOn (· ≤ ·) G)
    (hs : Comparisons S (Hits G)) (truth : HasSeries G S) :
    Compares (table G B) := by
  intro n x F
  obtain ⟨W,m,eval⟩ := truth n (fun a => (x a,F a))
  obtain ⟨p,hp,e⟩ := hs n W m
  rcases e with ⟨a,no⟩|⟨a,c,lt,y,z,ha,hc,k⟩
  · obtain ⟨q,hq,yes⟩ := (eval a _).mpr rfl
    obtain ⟨r,_,pr,qr⟩ := dir p hp q hq
    exact (no r pr _ (yes.mono qr)).elim
  have ey := (eval a y).mp ⟨p,hp,ha⟩
  have ez := (eval c z).mp ⟨p,hp,hc⟩
  subst y z
  refine ⟨a,c,lt,?_⟩
  intro j i hi
  have eq : Know G fun s => i.val s (root (x a j)) = i.val s (root (x c j)) :=
    ⟨p,hp,fun s ps => k s ps j i hi⟩
  have both := (h.evaluation (x a j) i).together (h.evaluation (x c j) i) dir
  apply (eq.together both dir).apply
  exact fun _ v => v.2.1.symm.trans (v.1.trans v.2.2)

end TT
