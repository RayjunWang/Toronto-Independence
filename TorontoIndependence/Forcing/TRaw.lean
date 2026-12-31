import TorontoIndependence.Forcing.TIndex

/-!
# A matching layer as a relation on addresses
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT
variable {I : Type 1}

def encoded (i : I) (x y : Address I) : Fact I := .inr ((i,x.1),x.2,y.2)

def raw (i : I) (p : Q I) : Reln (Address I) :=
  {v | v.1.1 = v.2.1 ∧ encoded i v.1 v.2 ∈ p.facts}

namespace raw
variable {i : I} {p q : Q I} {d : Bool} {x y z : Address I}

theorem mono (i : I) (e : p ≤ q) : raw i p ⊆ raw i q :=
  fun _ h => ⟨h.1,e h.2⟩
theorem restricted {D : Set (Layer I)} (mem : jump i ∈ D) (p : Q I) :
    raw i (res D p) = raw i p :=
  Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,mem⟩⟩

theorem not_in {D : Set (Layer I)} (off : jump i ∉ D) (p : Q I) :
    raw i (res D p) = ∅ := eq_empty_of_forall_notMem fun _ h => off h.2.2

theorem within (e : Edge (raw i p) d x y) : x.1 = y.1 := by
  cases d
  · exact e.1
  · exact Eq.symm e.1

theorem uniq (h : Edge (raw i p) d x y) (e : Edge (raw i p) d x z) : y = z := by
  apply Prod.ext ((within h).symm.trans (within e))
  cases d
  · exact (p.fit h.2 e.2 rfl).mp rfl
  · have eq : y.1 = z.1 := (within h).symm.trans (within e)
    exact (p.fit h.2 e.2 (congrArg (Prod.mk i) eq)).mpr rfl

theorem finite (i : I) (p : Q I) : (raw i p).Finite := by
  let f := fun u : Address I × Address I => encoded i u.1 u.2
  have m : MapsTo f (raw i p) p.facts := fun _ h => h.2
  apply p.fin.of_injOn m
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨(eq : a = c),_⟩ ⟨⟨a',b'⟩,⟨c',d'⟩⟩ ⟨(e : a' = c'),_⟩ hh
  simp only [f,encoded,Sum.inr.injEq,Prod.mk.injEq] at hh ⊢
  grind

theorem res_le_of_sub (h : raw i p ⊆ raw i q) : res {jump i} p ≤ q := by
  rintro (⟨(k|⟨j,x,n⟩),b⟩|⟨⟨j,c⟩,k,n⟩) ⟨he,hk⟩
  · cases (show none = some (i,true) from hk)
  · cases (Prod.mk.inj (Option.some.inj (show some (j,false) = some (i,true) from hk))).2
  · have eq : j = i := (Prod.mk.inj (Option.some.inj (show some (j,true) = some (i,true) from hk))).1
    subst j
    exact (h (a := ((c,k),(c,n))) ⟨rfl,he⟩).2

theorem insert_fwd (same : x.1 = y.1)
    (left : ¬ ∃ z, Edge (raw i p) false x z)
    (right : ¬ ∃ z, Edge (raw i p) true y z) :
    ∃ q ≥ p, raw i q = insert (x,y) (raw i p) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change a = c at same
  subst c
  let v := encoded i (a,b) (a,d)
  have fits : ∀ u ∈ p.facts, Fits v u := by
    rintro (⟨k,t⟩|⟨k,m,n⟩) hu
    · trivial
    · intro e
      change (i,a) = k at e
      subst k
      constructor
      · intro l
        change b = m at l
        subst m
        exact (left ⟨(a,n),rfl,hu⟩).elim
      · intro l
        change d = n at l
        subst n
        exact (right ⟨(a,m),rfl,hu⟩).elim
  have ok : ∀ {u}, u ∈ insert v p.facts → ∀ {w}, w ∈ insert v p.facts → Fits u w := by
    rintro u (rfl|he) w (rfl|hf)
    · exact fun _ => iff_of_true rfl rfl
    · exact fits _ hf
    · exact (fits _ he).symm
    · exact p.fit he hf
  let q : Q I := ⟨_,p.fin.insert v,@ok⟩
  refine ⟨q,subset_insert _ _,?_⟩
  ext z
  constructor
  · rintro ⟨eq,mem⟩
    rcases (show encoded i z.1 z.2 ∈ insert v p.facts from mem) with e|e
    · left
      rcases z with ⟨⟨u,j⟩,⟨w,k⟩⟩
      change u = w at eq
      simp only [v,encoded,Sum.inr.injEq,Prod.mk.injEq] at e ⊢
      grind
    · exact Or.inr ⟨eq,e⟩
  · rintro (rfl|h)
    · exact ⟨rfl,mem_insert _ _⟩
    · exact ⟨h.1,Or.inr h.2⟩

theorem add (same : x.1 = y.1)
    (left : ¬ ∃ z, Edge (raw i p) d x z)
    (right : ¬ ∃ z, Edge (raw i p) (!d) y z) :
    ∃ q ≥ p, raw i q = insert (pair d x y) (raw i p) := by
  cases d
  · exact insert_fwd same left right
  · exact insert_fwd same.symm right left

theorem trim {r : Q I} (pr : p ≤ r) (qr : q ≤ r) (i : I) :
    ∃ v, p ≤ v ∧ q ≤ v ∧ res {jump i}ᶜ r ≤ v ∧ raw i v = raw i p ∪ raw i q := by
  obtain ⟨u,pu,qu,e⟩ := (common pr qr).merge
  obtain ⟨v,old,other⟩ := paste {jump i} u r
  have rv : res {jump i}ᶜ r ≤ v := by rw [← other]; exact res_le _ _
  have uv : res {jump i} u ≤ v := by rw [← old]; exact res_le _ _
  refine ⟨v,res_split ((res_mono _ pu).trans uv) ((res_mono _ pr).trans rv),
    res_split ((res_mono _ qu).trans uv) ((res_mono _ qr).trans rv),rv,?_⟩
  have mem : jump i ∈ ({jump i} : Set (Layer I)) := rfl
  rw [← restricted mem v,old,restricted mem]
  ext w
  exact ⟨fun h => (show encoded i w.1 w.2 ∈ p.facts ∪ q.facts from e ▸ h.2).imp
    (fun m => ⟨h.1,m⟩) (fun m => ⟨h.1,m⟩),fun h => h.elim (fun e => mono i pu e) (fun e => mono i qu e)⟩

end raw
end TT
