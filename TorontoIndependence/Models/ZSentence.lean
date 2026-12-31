import TorontoIndependence.Models.ZTextTopology

/-!
# The Toronto problem as one sentence
-/
namespace Sets.Text
open FirstOrder Language
noncomputable section
variable {α : Type} {M : Type*} [Membership M M]

def bijection (X Y g : α) : L.Formula α :=
  (uni fun l t => belongs t (l g) ⟶ₛ both (fun r x y =>
    belongs x (r (l X)) ⊓ (belongs y (r (l Y)) ⊓ ordered (r t) x y))) ⊓
  ((uni fun l x => belongs x (l X) ⟶ₛ
    ex (fun r y => belongs y (r (l Y)) ⊓ edge (r (l g)) (r x) y)) ⊓
  ((uni fun l y => belongs y (l Y) ⟶ₛ
    ex (fun r x => belongs x (r (l X)) ⊓ edge (r (l g)) x (r y))) ⊓
  ((three fun l x y z => edge (l g) x y ⟶ₛ edge (l g) x z ⟶ₛ same y z) ⊓
   (three fun l x y z => edge (l g) x z ⟶ₛ edge (l g) y z ⟶ₛ same x y))))

def corresponding (X Y g u v : α) : L.Formula α :=
  two fun l x y => belongs x (l X) ⟶ₛ belongs y (l Y) ⟶ₛ edge (l g) x y ⟶ₛ
    (belongs x (l u) ↔ₛ belongs y (l v))

def homeomorphism (X Y T g : α) : L.Formula α :=
  bijection X Y g ⊓
  ((uni fun l v => belongs v (l T) ⟶ₛ ex (fun r u =>
    belongs u (r (l T)) ⊓ corresponding (r (l X)) (r (l Y)) (r (l g)) u (r v))) ⊓
   (uni fun l u => belongs u (l T) ⟶ₛ ex (fun r v =>
    belongs v (r (l T)) ⊓ corresponding (r (l X)) (r (l Y)) (r (l g)) (r u) v)))

def toronto (X T : α) : L.Formula α :=
  uni fun l Y => sub Y (l X) ⟶ₛ
    (ex fun r g => bijection (r (l X)) (r Y) g) ⟶ₛ
    (ex fun r g => homeomorphism (r (l X)) (r Y) (r (l T)) g)

/-- All Hausdorff Toronto spaces are discrete. -/
def problem : L.Sentence :=
  two fun _ X T => topology X T ⟶ₛ hausdorff X T ⟶ₛ toronto X T ⟶ₛ discrete X T

variable {v : α → M} {X Y T g a b : α}

@[simp] theorem bijection_read :
    (bijection X Y g).Realize v ↔ Bijection (v X) (v Y) (v g) := by
  simp only [bijection,three,two,both,uni_realize,ex_realize,ext_new,ext_old,Function.comp_apply,
    Formula.realize_inf,Formula.realize_imp,belongs_realize,same_realize,ordered_read,edge_read]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun t => ⟨t.pairs,t.total,t.onto,t.function,t.injective⟩⟩

@[simp] theorem corresponding_read : (corresponding X Y g a b).Realize v ↔
    ∀ x y, x ∈ v X → y ∈ v Y → Edge (v g) x y → (x ∈ v a ↔ y ∈ v b) := by
  simp [corresponding,two]

@[simp] theorem homeomorphism_read :
    (homeomorphism X Y T g).Realize v ↔ Homeomorphism (v X) (v Y) (v T) (v g) := by
  simp only [homeomorphism,uni_realize,ex_realize,ext_new,ext_old,Formula.realize_imp,
    Formula.realize_inf,belongs_realize,bijection_read,corresponding_read]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun t => ⟨t.toBijection,t.continuous,t.openMap⟩⟩

@[simp] theorem toronto_read : (toronto X T).Realize v ↔ TorontoSpace (v X) (v T) := by
  simp [toronto,TorontoSpace,Equinumerous]

theorem problem_read (M : Type*) [Membership M M] : M ⊨ problem ↔ Assertion M := by
  simp [Sentence.Realize,problem,two,Assertion]

end
end Sets.Text
