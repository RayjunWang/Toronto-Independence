import TorontoIndependence.Models.ZResult
import ConstructibleUniverse.SetTheory.ZFC.Constructible.ZFModel

/-!
# Interpreting the membership language in the constructible universe

The external library is Zike Liu's lean-constructible-universe. Its
language and the language of the Toronto sentence each have a single
binary symbol. The map below sends membership to membership.
-/
namespace Inner
open FirstOrder Language Constructible.Model Sets
noncomputable section

abbrev K := LCarrier.{1}

instance inK : Membership K K := ⟨fun y x => lCarrierMem x y⟩

def bridge : Sets.L →ᴸ Language.setTheory where
  onFunction := fun {_} f => nomatch (show Empty from f)
  onRelation := fun {n} f =>
    match (show Sets.Symbol n from f) with
    | .belongs => memRel

instance interpretation : bridge.IsExpansionOn K where
  map_onFunction := fun {_} f => nomatch (show Empty from f)
  map_onRelation := by
    intro n R x
    change Sets.Symbol n at R
    cases R
    rfl

theorem axioms (a : FirstOrder.SetTheory.ZFAxiom) : a.toProp K :=
  Theory.model_ZF_iff.mp lCarrier_models_ZF a

theorem ext {x y : K} : (∀ z, z ∈ x ↔ z ∈ y) → x = y := lCarrier_extensionality

/-- The finite list of parameters need only cover the variables
actually occurring in the formula. -/
theorem select {α : Type} [DecidableEq α] (φ : Sets.L.Formula (Option α))
    (v : α → K) (a : K) :
    ∃ s : K, ∀ x : K, x ∈ s ↔ x ∈ a ∧ φ.Realize (Text.extend v x) := by
  let I := φ.freeVarFinset
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin I
  let k (i : I) : Fin (n+1) :=
    Option.elim i.val (Fin.last n) (fun _ => (e i).castSucc)
  let w (j : Fin n) := Option.elim (e.symm j).val a v
  let ψ : Sets.L.Formula (Fin (n+1)) := φ.restrictFreeVar k
  have h := axioms (.separation n (bridge.onFormula ψ))
  change ∀ (q : Fin n → K) (A : K), ∃ S : K, ∀ x : K,
    x ∈ S ↔ x ∈ A ∧ (bridge.onFormula ψ).Realize (Fin.snoc q x) at h
  obtain ⟨s,m⟩ := h w a
  refine ⟨s,fun x => ?_⟩
  rw [m,bridge.realize_onFormula]
  apply and_congr_right'
  apply BoundedFormula.realize_restrictFreeVar (φ := φ) (f := k) (v := Fin.snoc w x)
    (Text.extend v x)
  intro i
  unfold k Text.extend
  cases h0 : i.val with
  | none => rw [Option.elim_none,Fin.snoc_last,Option.elim_none]
  | some t => simp only [Option.elim_some,Fin.snoc_castSucc,w,e.symm_apply_apply,h0]

theorem cut {α : Type} [DecidableEq α] (a : K) (v : α → K)
    (f : (α → Option α) → Option α → Sets.L.Formula (Option α))
    (P : K → Prop) (h : ∀ x, (f some none).Realize (Text.extend v x) ↔ P x) :
    ∃ s : K, ∀ x : K, x ∈ s ↔ x ∈ a ∧ P x := by
  obtain ⟨s,t⟩ := select (f some none) v a
  exact ⟨s,fun x => (t x).trans (and_congr_right' (h x))⟩

end
end Inner
