import TorontoIndependence.Models.ZBasic

/-!
# Collection and replacement from arbitrary name lists

Use the maximum principle once per direct child, without choosing a
representative ground child for an arbitrary element of the quotient.
-/
namespace BV
open Sets
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

namespace Name
variable {p : B} {a : Name B}

def total (a : Name B) (f : Name B → Name B → B) := ball a fun x => ⨆ y, f x y

def collected (a s : Name B) (f : Name B → Name B → B) := ball a fun x => bex s (f x)

theorem collect {f : Name B → Name B → B} (F : Cong₂ f) (a : Name B) :
    ∃ s, total a f ≤ collected a s f := by
  choose w hw using fun i => maximum (F.snd (a.sub i))
  let s := mk a.idx (fun _ => ⊤) w
  refine ⟨s,?_⟩
  unfold collected
  apply ballChildren (Cong.bex (.const s) F.fst)
  intro i p l k
  have h : p ≤ ⨆ y, f (a.sub i) y :=
    ballE (f := fun x => ⨆ y, f x y) l (k.trans (child a i))
  exact bexI (w i) (memI (y := s) i le_top (eqR _ _)) (h.trans (hw i))

end Name
open Name
namespace Ultra
variable (U : Ultra B) {P : U.World → U.World → Prop} {f : Name B → Name B → B}

theorem collection {A : U.World} (h : U.represents₂ P f)
    (k : ∀ x, x ∈ A → ∃ y, P x y) :
    ∃ S : U.World, ∀ x, x ∈ A → ∃ y, y ∈ S ∧ P x y := by
  obtain ⟨a,rfl⟩ := U.rep A
  have good : U.yes (total a f) := by
    apply (U.ball_iff (Cong.iSup h.1.fst)).mpr
    intro x m
    obtain ⟨z,hz⟩ := k _ m
    obtain ⟨y,rfl⟩ := U.rep z
    exact U.up (le_iSup _ y) ((h.2 x y).mpr hz)
  obtain ⟨s,hs⟩ := collect h.1 a
  have v := U.up hs good
  refine ⟨U.read s,?_⟩
  intro z hz
  obtain ⟨x,rfl⟩ := U.rep z
  have b := (U.ball_iff (Cong.bex (.const s) h.1.fst)).mp v x hz
  obtain ⟨y,m,hy⟩ := (U.bex_iff (h.1.snd x)).mp b
  exact ⟨U.read y,m,(h.2 x y).mp hy⟩

theorem image_predicate (h : U.represents₂ P f) (a : Name B) :
    U.represents (fun y => ∃ x, x ∈ U.read a ∧ P x y)
      (fun y => bex a (fun x => f x y)) := by
  refine ⟨Cong.bex (.const a) h.1.snd,?_⟩
  intro y
  rw [U.bex_iff (h.1.fst y)]
  exact (exists_congr fun x => and_congr_right' (h.2 x y)).trans
    (U.ex_read (P := fun x => x ∈ U.read a ∧ P x (U.read y))).symm

theorem replacement {A : U.World} (h : U.represents₂ P f)
    (k : ∀ x, x ∈ A → ∃! y, P x y) :
    ∃ S : U.World, ∀ y, y ∈ S ↔ ∃ x, x ∈ A ∧ P x y := by
  obtain ⟨a,rfl⟩ := U.rep A
  obtain ⟨c,hc⟩ := U.collection h fun x m => (k x m).exists
  obtain ⟨s,hs⟩ := U.separate (U.image_predicate h a) c
  refine ⟨s,fun y => ⟨fun t => ((hs y).mp t).2,?_⟩⟩
  rintro ⟨x,m,v⟩
  obtain ⟨u,mu,vu⟩ := hc x m
  exact (hs y).mpr ⟨(k x m).unique vu v ▸ mu,x,m,v⟩

theorem schema_sep (φ : L.Formula (Option ℕ)) (v : ℕ → U.World) (A : U.World) :
    ∃ S : U.World, ∀ x, x ∈ S ↔ x ∈ A ∧ unary φ v x :=
  (U.represent_unary φ v).elim fun _ h => U.separate h A

theorem schema_coll (φ : L.Formula (Option (Option ℕ))) (v : ℕ → U.World) (A : U.World)
    (k : ∀ x, x ∈ A → ∃ y, binary φ v x y) :
    ∃ S : U.World, ∀ x, x ∈ A → ∃ y, y ∈ S ∧ binary φ v x y :=
  (U.represent_binary φ v).elim fun _ h => U.collection h k

theorem schema_repl (φ : L.Formula (Option (Option ℕ))) (v : ℕ → U.World) (A : U.World)
    (k : ∀ x, x ∈ A → ∃! y, binary φ v x y) :
    ∃ S : U.World, ∀ y, y ∈ S ↔ ∃ x, x ∈ A ∧ binary φ v x y :=
  (U.represent_binary φ v).elim fun _ h => U.replacement h k

end Ultra
end
end BV
