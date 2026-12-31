import TorontoIndependence.Models.ZTextBasic

/-!
# First-order formulas for topology, separation and discreteness
-/
namespace Sets.Text
open FirstOrder Language
noncomputable section
variable {α : Type} {M : Type*} [Membership M M]

def isUnion (w a : α) : L.Formula α :=
  uni fun l x => belongs x (l w) ↔ₛ
    ex (fun r y => belongs y (r (l a)) ⊓ belongs (r x) y)

def isInter (w a b : α) : L.Formula α :=
  uni fun l x => belongs x (l w) ↔ₛ belongs x (l a) ⊓ belongs x (l b)

def topology (X T : α) : L.Formula α :=
  (uni fun l u => belongs u (l T) ⟶ₛ sub u (l X)) ⊓
  ((ex fun l u => belongs u (l T) ⊓ empty u) ⊓
  (belongs X T ⊓
  ((two fun l u v => belongs u (l T) ⟶ₛ belongs v (l T) ⟶ₛ
      ex (fun r w => belongs w (r (l T)) ⊓ isInter w (r u) (r v))) ⊓
   (uni fun l A => sub A (l T) ⟶ₛ
      ex (fun r w => belongs w (r (l T)) ⊓ isUnion w (r A))))))

def hausdorff (X T : α) : L.Formula α :=
  two fun l x y =>
    belongs x (l X) ⟶ₛ belongs y (l X) ⟶ₛ (same x y).not ⟶ₛ
      both (fun r u v => belongs u (r (l T)) ⊓ (belongs v (r (l T)) ⊓
        (belongs (r x) u ⊓ (belongs (r y) v ⊓
          (uni fun s z => belongs z (s u) ⟶ₛ (belongs z (s v)).not)))))

def discrete (X T : α) : L.Formula α :=
  uni fun l u => sub u (l X) ⟶ₛ belongs u (l T)

variable {v : α → M} {X T w a b : α}

@[simp] theorem union_read : (isUnion w a).Realize v ↔
    ∀ x, x ∈ v w ↔ ∃ u, u ∈ v a ∧ x ∈ u := by
  simp [isUnion]

@[simp] theorem inter_read : (isInter w a b).Realize v ↔
    ∀ x, x ∈ v w ↔ x ∈ v a ∧ x ∈ v b := by
  simp [isInter]

@[simp] theorem topology_read : (topology X T).Realize v ↔ Sets.Topology (v X) (v T) := by
  simp only [topology,uni_realize,ex_realize,two,Function.comp_apply,ext_old,ext_new,
    Formula.realize_inf,Formula.realize_imp,sub_read,empty_read,belongs_realize,
    inter_read,union_read]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun t => ⟨t.subsets,t.empty,t.full,t.inter,t.union⟩⟩

@[simp] theorem hausdorff_read : (hausdorff X T).Realize v ↔ Hausdorff (v X) (v T) := by
  simp [hausdorff,two,both,Hausdorff]

@[simp] theorem discrete_read : (discrete X T).Realize v ↔ Discrete (v X) (v T) := by
  simp [discrete,Discrete]

end
end Sets.Text
