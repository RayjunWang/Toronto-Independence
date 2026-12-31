import TorontoIndependence.Forcing.TWords

/-!
# Short paths and avoidance

When a new partner y is chosen, exclude short old-word connections
between y and any starting vertex or previous edge endpoint, in either
direction. A path to a starting vertex can then be shortened to one
that omits the new edge. This proof uses no partition hypotheses.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT

variable {I : Type 1} {J : Type}
variable {K : Set (Move I)} {R : Reln (Pt I)} {s : Q I} {a x y z : Pt I} {m n : ℕ}

inductive Path (K : Set (Move I)) (R : Reln (Pt I)) (s : Q I) (a : Pt I) :
    ℕ → Pt I → Prop
  | nil : Path K R s a 0 a
  | stay {n : ℕ} {x : Pt I} : Path K R s a n x → Path K R s a (n+1) x
  | letter {n : ℕ} {x : Pt I} {h : Move I} : Path K R s a n x → h ∈ K → Path K R s a (n+1) (h s x)
  | edge {n : ℕ} {x y : Pt I} {d : Bool} : Path K R s a n x → Edge R d x y → Path K R s a (n+1) y

def FromOld (K : Set (Move I)) (s : Q I) (n : ℕ) (x z : Pt I) :=
  ∃ h ∈ words K n, h s x = z

namespace FromOld
theorem id (K : Set (Move I)) (s : Q I) (x : Pt I) (n : ℕ) : FromOld K s n x x :=
  ⟨_,words.one _ _,rfl⟩
theorem next (e : FromOld K s n x z) (le : n ≤ m) : FromOld K s m x z := by
  obtain ⟨h,hh,rfl⟩ := e
  exact ⟨_,words.longer _ le hh,rfl⟩
theorem more (e : FromOld K s n x z) {u : Move I} (hu : u ∈ K) :
    FromOld K s (n+1) x (u s z) := by
  obtain ⟨h,hh,rfl⟩ := e
  exact ⟨_,words.add hh hu,rfl⟩
end FromOld

namespace Path

theorem last (e : Path K R s a n z) : FromOld K s n a z ∨
    ∃ b ∈ ends R, FromOld K s n b z := by
  induction e with
  | nil => exact Or.inl (.id _ _ _ _)
  | stay _ ih =>
    rcases ih with o|⟨b,m,u⟩
    · exact Or.inl (o.next (Nat.le_succ _))
    · exact Or.inr ⟨b,m,u.next (Nat.le_succ _)⟩
  | letter _ h ih =>
    rcases ih with o|⟨b,m,u⟩
    · exact Or.inl (o.more h)
    · exact Or.inr ⟨b,m,u.more h⟩
  | edge _ h _ => exact Or.inr ⟨_,h.rev.start,.id _ _ _ _⟩

theorem initial (e : Path K R s a n z)
    (avoid : ∀ u ∈ words K n, u s a ∉ ends R) : FromOld K s n a z := by
  induction e with
  | nil => exact .id _ _ _ _
  | stay _ ih => exact (ih (fun _ h => avoid _ (Or.inl h))).next (Nat.le_succ _)
  | letter _ hu ih => exact (ih (fun _ h => avoid _ (Or.inl h))).more hu
  | edge _ edge ih =>
    obtain ⟨u,hu,rfl⟩ := ih (fun _ h => avoid _ (Or.inl h))
    exact (avoid _ (Or.inl hu) edge.start).elim

theorem erase {d : Bool} (e : Path K (insert (pair d x y) R) s a n z)
    (le : n ≤ m) (toY : ¬ FromOld K s m a y)
    (out : ∀ b ∈ ends R, ¬ FromOld K s m b y)
    (back : ∀ b ∈ ends R, ¬ FromOld K s m y b) :
    Path K R s a n z ∨ (Path K R s a n x ∧ FromOld K s n y z) := by
  induction e with
  | nil => exact Or.inl .nil
  | stay _ ih =>
    rcases ih (Nat.le_of_succ_le le) with o|⟨e,f⟩
    · exact Or.inl o.stay
    · exact Or.inr ⟨e.stay,f.next (Nat.le_succ _)⟩
  | letter _ h ih =>
    rcases ih (Nat.le_of_succ_le le) with o|⟨e,f⟩
    · exact Or.inl (o.letter h)
    · exact Or.inr ⟨e.stay,f.more h⟩
  | edge _ h ih =>
    have lm := Nat.le_of_succ_le le
    have prev := ih lm
    rcases edge_insert h with old|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
    · rcases prev with o|⟨_,f⟩
      · exact Or.inl (o.edge old)
      · exact (back _ old.start (f.next lm)).elim
    · exact Or.inr ⟨(prev.elim id And.left).stay,.id _ _ _ _⟩
    · rcases prev with o|⟨e,_⟩
      · rcases o.last with direct|⟨b,hb,w⟩
        · exact (toY (direct.next lm)).elim
        · exact (out b hb (w.next lm)).elim
      · exact Or.inl e.stay

end Path

def Shield (K : Set (Move I)) (n : ℕ) (a : Tuple I J) (c : J → J → Prop)
    (R : Reln (Pt I)) (p : Q I) :=
  ∀ s ≥ p, ∀ j l, ¬ c j l → ¬ Path K R s (a j) n (a l)

def Secluded (K : Set (Move I)) (n : ℕ) (y : Pt I) (Z : Set (Pt I)) (p : Q I) :=
  ∀ s ≥ p, ∀ z ∈ Z, ¬ FromOld K s n y z ∧ ¬ FromOld K s n z y

variable {p q : Q I} {u : Tuple I J} {c : J → J → Prop}

theorem Shield.mono (h : Shield K n u c R p) (pq : p ≤ q) : Shield K n u c R q :=
  fun _ m => h _ (pq.trans m)

theorem Shield.add (h : Shield K n u c R p)
    (free : Secluded K n y (ends R ∪ range u) p) (d : Bool) (x : Pt I) :
    Shield K n u c (insert (pair d x y) R) p := by
  intro s ps j k ne e
  have a := free s ps
  rcases e.erase le_rfl (a _ (Or.inr (mem_range_self j))).2
    (fun b hb => (a _ (Or.inl hb)).2) (fun b hb => (a _ (Or.inl hb)).1) with o|⟨_,f⟩
  · exact h _ ps j k ne o
  · exact (a _ (Or.inr (mem_range_self k))).1 f

theorem seclude {T : Scene I} {S : Set I} {D : Set (Layer I)} (h : Space S D T)
    (ik : K ⊆ T.moves) (fk : K.Finite) (n : ℕ) {Z : Set (Pt I)} (fz : Z.Finite)
    (p : Q I) :
    ∃ q ≥ p, ∃ L : Set (Pt I), L.Finite ∧ ∀ y ∉ L, Secluded K n y Z (res D q) := by
  let W := words K n
  have f := words.fin fk n
  have sub := words.group h.group ik n
  have inc : W ∪ inv '' W ⊆ T.moves :=
    union_subset sub (by rintro _ ⟨m,hm,rfl⟩; exact h.group.rev (sub hm))
  obtain ⟨q,pq,L,fl,ok⟩ := preimages h inc (f.union (f.image _)) fz p
  refine ⟨q,pq,L,fl,?_⟩
  intro y hy s qs z hz
  have forbid : ∀ m ∈ W ∪ inv '' W, m s y ≠ z := by
    intro m hm eq
    obtain ⟨t,qt,e,_⟩ := attach qs
    have mt : m t y = z := (((h.act (inc hm)).moves y).uses.eq e).trans eq
    exact hy (ok _ qt _ hm y (mt.symm ▸ hz))
  constructor
  · rintro ⟨m,hm,e⟩
    exact forbid _ (Or.inl hm) e
  · rintro ⟨m,hm,e⟩
    exact forbid _ (Or.inr (mem_image_of_mem inv hm)) ((m s).symm_apply_eq.mpr e.symm)

end TT
