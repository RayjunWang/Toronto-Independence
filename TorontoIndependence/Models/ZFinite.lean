import TorontoIndependence.Models.ZSentence

/-!
# The individual axioms of ZFC as sentences
-/
namespace Sets.Text
open FirstOrder Language
noncomputable section
variable {α : Type} {M : Type*} [Membership M M]

def extensionality : L.Sentence :=
  two fun _ x y => (uni fun r z => belongs z (r x) ↔ₛ belongs z (r y)) ⟶ₛ same x y

def emptySet : L.Sentence := ex fun _ x => empty x

def pairing : L.Sentence := two fun _ x y => ex fun r t => pair t (r x) (r y)

def union : L.Sentence := uni fun _ x => ex fun r t => isUnion t (r x)

def powerset : L.Sentence :=
  uni fun _ x => ex fun l t => uni fun r z => belongs z (r t) ↔ₛ sub z (r (l x))

def infinity : L.Sentence :=
  ex fun _ t => (ex fun r e => belongs e (r t) ⊓ empty e) ⊓
    (uni fun l x => belongs x (l t) ⟶ₛ
      ex (fun r y => belongs y (r (l t)) ⊓ succ (r x) y))

def regularity : L.Sentence :=
  uni fun _ x => (ex fun l z => belongs z (l x)) ⟶ₛ
    ex (fun l y => belongs y (l x) ⊓ (uni fun r z =>
      belongs z (r (l x)) ⟶ₛ (belongs z (r y)).not))

def choiceGraph (A g : α) : L.Formula α :=
  (uni fun l t => belongs t (l g) ⟶ₛ
    both (fun r x y => belongs x (r (l A)) ⊓ (belongs y x ⊓ ordered (r t) x y))) ⊓
  (uni fun l x => belongs x (l A) ⟶ₛ
    ex (fun r y => belongs y (r x) ⊓ (edge (r (l g)) (r x) y ⊓
      (uni fun s z => edge (s (r (l g))) (s (r x)) z ⟶ₛ same z (s y)))))

def choice : L.Sentence :=
  uni fun _ A =>
    (uni fun l x => belongs x (l A) ⟶ₛ ex (fun r y => belongs y (r x))) ⟶ₛ
    ex (fun r g => choiceGraph (r A) g)

@[simp] theorem choiceGraph_read {v : α → M} {A g : α} :
    (choiceGraph A g).Realize v ↔ ChoiceGraph (v A) (v g) := by
  simp [choiceGraph,both,ChoiceGraph]

theorem ext_read : M ⊨ extensionality ↔
    ∀ x y : M, (∀ z, z ∈ x ↔ z ∈ y) → x = y := by
  simp [Sentence.Realize,extensionality,two]

theorem emptySet_read : M ⊨ emptySet ↔ ∃ x : M, Sets.IsEmpty x := by
  simp [Sentence.Realize,emptySet]

theorem pairing_read : M ⊨ pairing ↔ ∀ x y : M, ∃ t, Pair t x y := by
  simp [Sentence.Realize,pairing,two]

theorem union_set_read : M ⊨ union ↔
    ∀ x : M, ∃ t : M, ∀ z, z ∈ t ↔ ∃ y, y ∈ x ∧ z ∈ y := by
  simp [Sentence.Realize,union]

theorem power_read : M ⊨ powerset ↔ ∀ x : M, ∃ t : M, ∀ z, z ∈ t ↔ IsSub z x := by
  simp [Sentence.Realize,powerset]

theorem infinity_read : M ⊨ infinity ↔
    ∃ t : M, (∃ e, e ∈ t ∧ Sets.IsEmpty e) ∧ ∀ x, x ∈ t → ∃ y, y ∈ t ∧ Successor x y := by
  simp [Sentence.Realize,infinity]

theorem regularity_read : M ⊨ regularity ↔
    ∀ x : M, (∃ z, z ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ x → z ∉ y := by
  simp [Sentence.Realize,regularity]

theorem choice_read : M ⊨ choice ↔
    ∀ A : M, (∀ x, x ∈ A → ∃ y, y ∈ x) → ∃ g, ChoiceGraph A g := by
  simp [Sentence.Realize,choice]

end
end Sets.Text
