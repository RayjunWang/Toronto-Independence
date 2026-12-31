import TorontoIndependence.Forcing.TScene

/-!
# Reading and extending finite assignments of bits
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT
variable {I : Type 1}

theorem finite_indices {A B : Type*} {g : A → B} {F : Set B}
    (fin : F.Finite) (sub : F ⊆ range g) : ∃ E : Set A, E.Finite ∧ F ⊆ g '' E := by
  have := fin.to_subtype
  choose f hf using (show ∀ b : F, ∃ a, g a = b.val from fun b => sub b.property)
  exact ⟨range f,finite_range _,fun b h => ⟨_,mem_range_self ⟨b,h⟩,hf _⟩⟩

namespace Q

open Classical in
noncomputable def bit (k : BKey I) (p : Q I) : Bool := decide (.inl (k,true) ∈ p.facts)
def BitAt (k : BKey I) (p : Q I) (b : Bool) : Prop := .inl (k,b) ∈ p.facts

variable {p q : Q I} {k : BKey I} {b : Bool}

theorem BitAt.mono (h : BitAt k p b) (e : p ≤ q) : BitAt k q b := e h

theorem BitAt.value (h : BitAt k p b) : bit k p = b := by
  classical
  cases b
  · have ne : Sum.inl (k,true) ∉ p.facts :=
      fun e => Bool.noConfusion (show false = true from p.fit h e rfl)
    simp [bit,ne]
  · unfold BitAt at h
    simp [bit,h]

theorem BitAt.stable (h : BitAt k p b) : Holds p (bit k) b := fun _ m => (h.mono m).value

theorem bit_extend (h : ∀ b', BitAt k p b' → b' = b) :
    ∃ q ≥ p, BitAt k q b := by
  let f : Fact I := .inl (k,b)
  have cmp : ∀ a ∈ p.facts, Fits a f := by
    rintro (⟨l,t⟩|⟨l,j,m⟩) he
    · rintro rfl
      exact h _ he
    · trivial
  refine ⟨⟨insert f _,p.fin.insert _,?_⟩,subset_insert _ _,mem_insert _ _⟩
  rintro u (rfl|hu) v (rfl|hv)
  · exact fun _ => rfl
  · exact (cmp _ hv).symm
  · exact cmp _ hu
  · exact p.fit hu hv

theorem bit_name {D : Set (Layer I)} (h : layer (.inl (k,true)) ∈ D) : Name D (bit k) := by
  classical
  constructor
  · intro p
    simp [bit,res,h]
  · intro p
    obtain ⟨q,pq,ok⟩ := bit_extend (p := p) (k := k) (b := bit k p)
      (fun _ h => h.value.symm)
    exact ⟨q,pq,ok.stable.fixed⟩

theorem bit_unassigned (p : Q I) (k : BKey I) :
    ∃ q ≥ p, BitAt k q (bit k p) :=
  bit_extend (fun _ e => e.value.symm)

def colorKey (i : I) (x : Pt I) (n : ℕ) : BKey I := .inr (i,x,n)
def mark (i : I) (z : Pt I × ℕ × Bool) : Fact I := .inl (colorKey i z.1 z.2.1,z.2.2)

open TorontoCopy

def colors (i : I) (p : Q I) : Bits (Pt I) := mark i ⁻¹' p.facts
noncomputable def table (i : I) (p : Q I) (x : Pt I) (n : ℕ) := bit (colorKey i x n) p

variable {i : I} {A B : Bits (Pt I)}

theorem mark_inj (i : I) : Injective (mark i) := by
  rintro ⟨x,k,b⟩ ⟨y,n,d⟩ eq
  simpa only [mark,colorKey,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,true_and,and_assoc] using eq

theorem good (i : I) (p : Q I) : Good (colors i p) :=
  ⟨p.fin.preimage (mark_inj i).injOn,fun a b => p.fit (a := mark i _) a (b := mark i _) b rfl⟩

theorem colors_mono (i : I) (pq : p ≤ q) : colors i p ⊆ colors i q := fun _ h => pq h

theorem table_ok (i : I) (p : Q I) : Ext (colors i p) (table i p) :=
  fun _ _ _ e => BitAt.value e

theorem colors_le (h : colors i p ⊆ colors i q) : res {dye i} p ≤ q := by
  rintro (⟨(⟨x,y⟩|⟨j,x,n⟩),b⟩|⟨⟨j,u⟩,w⟩) ⟨he,hk⟩
  · cases (show (none : Layer I) = some (i,false) from hk)
  · have eq : j = i := (Prod.mk.inj (Option.some.inj hk)).1
    subst j
    exact h (a := (x,n,b)) he
  · cases (Prod.mk.inj (Option.some.inj (show some (j,true) = some (i,false) from hk))).2

theorem as_colors (i : I) (ok : Good A) : ∃ p : Q I, Over {dye i} p ∧ colors i p = A := by
  have valid : ∀ ⦃a⦄, a ∈ mark i '' A → ∀ ⦃b⦄, b ∈ mark i '' A → Fits a b := by
    rintro _ ⟨⟨x,k,u⟩,hx,rfl⟩ _ ⟨⟨y,n,v⟩,hy,rfl⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj (Sum.inr.inj e)).2
    exact ok.agree hx hy
  refine ⟨⟨_,ok.fin.image (mark i),@valid⟩,?_,(mark_inj i).preimage_image A⟩
  rintro _ ⟨a,_,rfl⟩
  exact rfl

theorem colors_write (ok : Good A) (h : colors i p ⊆ A) :
    ∃ q ≥ p, colors i q = A ∧ res {dye i}ᶜ q = res {dye i}ᶜ p := by
  obtain ⟨v,hv,eq⟩ := as_colors i ok
  obtain ⟨q,pq,e,f⟩ := attach (colors_le (p := p) (q := v) (h.trans eq.ge))
  rw [hv.eq] at e
  have g : colors i (res {dye i} q) = colors i q := by
    ext a
    exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩
  exact ⟨q,pq,by rw [← g,e,eq],f⟩

theorem colors_compat {D : Set (Layer I)} (di : dye i ∉ D) (q : Q I) :
    colors i (res D q) = ∅ := by
  exact eq_empty_of_forall_notMem fun _ h => di h.2

end Q
end TT
