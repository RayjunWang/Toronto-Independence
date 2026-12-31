import TorontoIndependence.Models.ZLocal

/-!
# From the local tests to an internal homeomorphism
-/
namespace BV
open Sets Name
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]
namespace Ultra
variable (U : Ultra B) {X A C D T : U.World}
variable {r : Name B → Name B → B} {R : U.World → U.World → Prop}

theorem pull_open (s : Basis X D) (t : Generates X D T) (h : U.represents₂ R r)
    (l : Local A C D R) (v : U.World) (o : v ∈ T) :
    ∃ u, u ∈ T ∧ ∀ x y, x ∈ A → y ∈ C → R x y → (x ∈ u ↔ y ∈ v) := by
  obtain ⟨a,rfl⟩ := U.rep A
  obtain ⟨c,rfl⟩ := U.rep C
  obtain ⟨d,rfl⟩ := U.rep D
  obtain ⟨w,rfl⟩ := U.rep v
  let good (z : U.World) :=
    ∃ e, e ∈ U.read d ∧ z ∈ e ∧
      ∀ x y, x ∈ U.read a → y ∈ U.read c → R x y → x ∈ e → y ∈ U.read w
  have repr : U.represents good (preOpen a c d r w) := ⟨pre_cong,fun _ => U.pre_iff h⟩
  obtain ⟨u,m⟩ := U.separate repr X
  refine ⟨u,(t u).mpr ⟨fun x p => ((m x).mp p).1,?_⟩,?_⟩
  · intro x p
    obtain ⟨_,e,b,g,f⟩ := (m x).mp p
    exact ⟨e,b,g,fun y ye => (m y).mpr ⟨s.subsets e b y ye,e,b,ye,f⟩⟩
  · intro x y i j k
    constructor
    · intro p
      obtain ⟨_,_,_,g,f⟩ := (m x).mp p
      exact f x y i j k g
    · intro p
      obtain ⟨b,g,yb,sub⟩ := ((t _).mp o).2 y p
      obtain ⟨e,f,xe,cl⟩ := l x y i j k b g yb
      exact (m x).mpr ⟨s.subsets e f x xe,e,f,xe,fun z w u v r q =>
        sub _ (cl z w u v r q)⟩

theorem edge_repr (g : Name B) :
    U.represents₂ (Edge (U.read g)) (edge g) :=
  ⟨⟨fun y => Cong.edge (.const g) .id (.const y),
    fun x => Cong.edge (.const g) (.const x) .id⟩,fun _ _ => U.edge_iff⟩

theorem edge_flip (g : Name B) :
    U.represents₂ (fun x y => Edge (U.read g) y x) (fun x y => edge g y x) :=
  ⟨⟨(U.edge_repr g).1.snd,(U.edge_repr g).1.fst⟩,fun _ _ => U.edge_iff⟩

theorem homeo {Y : U.World} {g : Name B} (s : Basis X D) (t : Generates X D T)
    (b : Bijection X Y (U.read g)) (f : Local X Y D (Edge (U.read g)))
    (k : Local Y X D (fun x y => Edge (U.read g) y x)) :
    Homeomorphism X Y T (U.read g) := by
  refine ⟨b,U.pull_open s t (U.edge_repr g) f,?_⟩
  intro u m
  obtain ⟨v,n,w⟩ := U.pull_open s t (U.edge_flip g) k u m
  exact ⟨v,n,fun x y i j e => (w y x j i e).symm⟩

end Ultra
end
end BV
