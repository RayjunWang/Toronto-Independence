import TorontoIndependence.Forcing.TProduct

/-!
# Local decisions

A function of conditions names a ground element when its value is fixed
on a dense collection of cones. Every comparison in the construction
takes place on finite information, without an assumed generic filter.
-/

open Set Function TorontoRanks TT.Q
namespace TT
universe u v
variable {I : Type 1} {A : Type u} {B : Type v}
variable {p q r s : Q I} {D E : Set (Layer I)} {f : Q I → A}

def Above (p : Q I) (P : Q I → Prop) : Prop := ∀ q ≥ p, P q
def Holds (p : Q I) (f : Q I → A) (a : A) : Prop := Above p fun q => f q = a
def FixedAt (p : Q I) (f : Q I → A) : Prop := Holds p f (f p)
def Settles (f : Q I → A) := ∀ p, ∃ q ≥ p, FixedAt q f
def Uses (D : Set (Layer I)) (f : Q I → A) : Prop := ∀ p, f (res D p) = f p

structure Name (D : Set (Layer I)) (f : Q I → A) : Prop where
  uses : Uses D f
  stable : Settles f

theorem Above.now {P : Q I → Prop} (h : Above p P) : P p := h p le_rfl
theorem Above.mono {P : Q I → Prop} (h : Above p P) (pq : p ≤ q) : Above q P :=
  fun r qr => h r (pq.trans qr)
theorem Above.imp {P R : Q I → Prop} (h : Above p P) (i : ∀ q ≥ p, P q → R q) : Above p R :=
  fun q pq => i q pq (h q pq)

theorem Holds.now {a : A} (h : Holds p f a) : f p = a := h _ le_rfl
theorem Holds.mono {a : A} (h : Holds p f a) (pq : p ≤ q) : Holds q f a :=
  fun r qr => h r (pq.trans qr)
theorem Holds.fixed {a : A} (h : Holds p f a) : FixedAt p f :=
  fun q pq => (h q pq).trans h.now.symm
theorem FixedAt.mono (h : FixedAt p f) (pq : p ≤ q) : FixedAt q f :=
  fun r qr => (h r (pq.trans qr)).trans (h q pq).symm

theorem Uses.eq (u : Uses D f) (eq : res D p = res D q) : f p = f q :=
  (u p).symm.trans ((congrArg f eq).trans (u q))
theorem Uses.mono (u : Uses D f) (de : D ⊆ E) : Uses E f :=
  fun p => u.eq (res_res de p)

theorem Name.mono (u : Name D f) (de : D ⊆ E) : Name E f := ⟨u.uses.mono de,u.stable⟩

theorem Uses.restrict (u : Uses D f) {a : A} (h : Holds p f a) : Holds (res D p) f a := by
  intro q pq
  obtain ⟨r,pr,eq,_⟩ := attach pq
  exact (u.eq eq.symm).trans (h r pr)

theorem Uses.lower (u : Uses D f) (h : FixedAt p f) : FixedAt (res D p) f :=
  (u.restrict h).fixed

theorem Uses.force {P : Q I → Prop} (u : Uses D P) (h : Above p P) : Above (res D p) P := by
  intro q pq
  obtain ⟨r,pr,eq,_⟩ := attach pq
  exact (u.eq eq) ▸ (h r pr)

theorem Name.const (D : Set (Layer I)) (a : A) : Name D (fun _ => a) :=
  ⟨fun _ => rfl,fun p => ⟨p,le_rfl,fun _ _ => rfl⟩⟩

theorem Name.bind {g : Q I → A → B}
    (h : Name D f) (l : ∀ a, Name D (fun p => g p a)) :
    Name D (fun p => g p (f p)) := by
  constructor
  · intro p
    dsimp only
    rw [h.uses p]
    exact (l _).uses p
  · intro p
    obtain ⟨q,pq,hq⟩ := h.stable p
    obtain ⟨r,qr,hr⟩ := (l (f q)).stable q
    refine ⟨r,pq.trans qr,?_⟩
    intro s rs
    dsimp only
    rw [hq s (qr.trans rs),hq r qr]
    exact hr s rs

theorem Name.map (h : Name D f) (u : A → B) : Name D (fun p => u (f p)) :=
  h.bind (g := fun _ => u) (fun _ => .const _ _)

theorem Name.pair {g : Q I → B} (h : Name D f) (l : Name D g) :
    Name D (fun p => (f p,g p)) :=
  h.bind (g := fun p a => (a,g p)) (fun a => l.map (Prod.mk a))

theorem finite_step {F : Set A} (ff : F.Finite) {P : A → Q I → Prop}
    (step : ∀ a ∈ F, ∀ p : Q I, ∃ q ≥ p, P a q)
    (mono : ∀ a ∈ F, ∀ p q, p ≤ q → P a p → P a q) (p : Q I) :
    ∃ q ≥ p, ∀ a ∈ F, P a q := by
  classical
  induction F,ff using Set.Finite.induction_on with
  | empty => exact ⟨p,le_rfl,by simp⟩
  | @insert a F _ _ ih =>
    obtain ⟨q,pq,hq⟩ := ih (fun b h => step b (Or.inr h)) (fun b h => mono b (Or.inr h))
    obtain ⟨r,qr,hr⟩ := step a (mem_insert _ _) q
    refine ⟨r,pq.trans qr,?_⟩
    rintro b (rfl|hb)
    · exact hr
    · exact mono _ (Or.inr hb) q r qr (hq b hb)

theorem decideMany {F : Set A} (ff : F.Finite) (g : A → Q I → B)
    (hg : ∀ a ∈ F, Settles (g a)) (p : Q I) :
    ∃ q ≥ p, ∀ a ∈ F, FixedAt q (g a) :=
  finite_step (P := fun a q => FixedAt q (g a)) ff hg
    (fun _ _ _ _ e h => h.mono e) p

theorem decideOld {F : Set A} (ff : F.Finite) (g : A → Q I → B)
    (hg : ∀ a ∈ F, Name D (g a)) (p : Q I) :
    ∃ q ≥ p, res Dᶜ q = res Dᶜ p ∧ ∀ a ∈ F, FixedAt q (g a) := by
  obtain ⟨q,pq,hq⟩ := decideMany ff g (fun a h => (hg a h).stable) p
  obtain ⟨r,pr,e,k⟩ := attach ((res_le D p).trans pq)
  refine ⟨r,pr,k,fun a h => ?_⟩
  exact ((hg a h).uses.lower (hq _ h)).mono (by rw [← e]; exact res_le _ _)

theorem Uses.of_subset {g : Q I → B} (u : Uses D f) (v : Uses D g) (t : A → B → Prop) :
    Uses D (fun q => t (f q) (g q)) := by
  intro q
  dsimp only
  rw [u q,v q]

theorem dense_proof {P : Q I → Prop} (hu : Uses D P) (h : ∀ q ≥ p, ∃ r ≥ q, Above r P)
    (s : Q I) (hs : res D p ≤ s) : ∃ r ≥ s, res Dᶜ r = res Dᶜ s ∧ Above r P := by
  obtain ⟨u,pu,eq,_⟩ := attach hs
  obtain ⟨v,uv,hv⟩ := h u pu
  obtain ⟨r,sr,e,k⟩ := attach (show res D s ≤ v by rw [← eq]; exact (res_le D u).trans uv)
  exact ⟨r,sr,k,(hu.force hv).mono (by rw [← e]; exact res_le _ _)⟩

open Cardinal in
theorem embed {A : Type 1} {U : Set A} (h : ¬ U.Countable) :
    ∃ g : Rk → A, Injective g ∧ ∀ i, g i ∈ U := by
  have le : #Rk ≤ #U := by
    rw [TorontoNames.card_index,aleph_one_le_iff,← not_le,mk_le_aleph0_iff]
    exact h
  obtain ⟨f⟩ := (le_def _ _).mp le
  exact ⟨fun a => (f a).val,Subtype.val_injective.comp f.injective,fun a => (f a).property⟩

def zero : Rk := ⟨0,Ordinal.omega_pos _⟩
theorem larger (a : Rk) : ∃ b, a < b := by
  obtain ⟨b,h⟩ := bound (countable_singleton a) id
  exact ⟨b,h a rfl⟩

theorem Q.ccc {A : Set (Q I)} (ac : ∀ p ∈ A, ∀ q ∈ A, Cmp p q → p = q) :
    A.Countable := by
  by_contra bad
  obtain ⟨f,inj,mem⟩ := embed bad
  obtain ⟨g,up,pair⟩ := knaster f
  obtain ⟨b,lt⟩ := larger zero
  exact (up lt).ne (inj (ac _ (mem _) _ (mem _) (pair _ _ lt)))

theorem outcomes {A : Type 1} (f : Q I → A) :
    {a | ∃ p, Holds p f a}.Countable := by
  by_contra bad
  obtain ⟨g,inj,mem⟩ := embed bad
  choose p hp using (show ∀ i, ∃ p, Holds p f (g i) from mem)
  obtain ⟨z,up,pair⟩ := knaster p
  obtain ⟨b,lt⟩ := larger zero
  obtain ⟨r,le,lr,_⟩ := (pair _ _ lt).merge
  exact (up lt).ne (inj (((hp _ ) r le).symm.trans ((hp _) r lr)))

end TT
