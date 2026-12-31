import TorontoIndependence.Models.ZTheory

/-!
# The internal Toronto assertion

Here M has just equality and membership. All families, open sets,
subspaces and bijections must be elements of M. In particular there is
no quantification over external subsets of M in the Toronto assertion.
-/
namespace Sets
variable {M : Type*} [Membership M M]

structure Topology (X T : M) : Prop where
  subsets : ∀ u, u ∈ T → IsSub u X
  empty : ∃ u, u ∈ T ∧ IsEmpty u
  full : X ∈ T
  inter : ∀ u v, u ∈ T → v ∈ T → ∃ w, w ∈ T ∧ ∀ x, x ∈ w ↔ x ∈ u ∧ x ∈ v
  union : ∀ A, IsSub A T → ∃ w, w ∈ T ∧ ∀ x, x ∈ w ↔ ∃ u, u ∈ A ∧ x ∈ u

def Hausdorff (X T : M) :=
  ∀ x y, x ∈ X → y ∈ X → x ≠ y →
    ∃ u v, u ∈ T ∧ v ∈ T ∧ x ∈ u ∧ y ∈ v ∧ ∀ z, z ∈ u → z ∉ v

def Discrete (X T : M) := ∀ u, IsSub u X → u ∈ T

/-- All edges are Kuratowski pairs and the graph contains nothing else. -/
structure Bijection (X Y g : M) : Prop where
  pairs : ∀ t, t ∈ g → ∃ x y, x ∈ X ∧ y ∈ Y ∧ Ordered t x y
  total : ∀ x, x ∈ X → ∃ y, y ∈ Y ∧ Edge g x y
  onto : ∀ y, y ∈ Y → ∃ x, x ∈ X ∧ Edge g x y
  function : ∀ x y z, Edge g x y → Edge g x z → y = z
  injective : ∀ x y z, Edge g x z → Edge g y z → x = y

def Equinumerous (X Y : M) := ∃ g, Bijection X Y g

/-- Open sets on Y are precisely the traces of members of T. The
two implications say that their inverse images are exactly T, with
equality tested on the graph of the bijection. -/
structure Homeomorphism (X Y T g : M) : Prop extends Bijection X Y g where
  continuous : ∀ v, v ∈ T → ∃ u, u ∈ T ∧
    ∀ x y, x ∈ X → y ∈ Y → Edge g x y → (x ∈ u ↔ y ∈ v)
  openMap : ∀ u, u ∈ T → ∃ v, v ∈ T ∧
    ∀ x y, x ∈ X → y ∈ Y → Edge g x y → (x ∈ u ↔ y ∈ v)

def TorontoSpace (X T : M) :=
  ∀ Y, IsSub Y X → Equinumerous X Y → ∃ g, Homeomorphism X Y T g

def Assertion (M : Type*) [Membership M M] :=
  ∀ X T : M, Topology X T → Hausdorff X T → TorontoSpace X T → Discrete X T

/-! Auxiliary characterizations used to check the construction. -/

def BasicOpen (D u : M) :=
  ∀ x, x ∈ u → ∃ d, d ∈ D ∧ x ∈ d ∧ IsSub d u

structure Basis (X D : M) : Prop where
  subsets : ∀ d, d ∈ D → IsSub d X
  cover : ∀ x, x ∈ X → ∃ d, d ∈ D ∧ x ∈ d
  refine : ∀ d e x, d ∈ D → e ∈ D → x ∈ d → x ∈ e →
    ∃ c, c ∈ D ∧ x ∈ c ∧ IsSub c d ∧ IsSub c e

def Generates (X D T : M) := ∀ u, u ∈ T ↔ IsSub u X ∧ BasicOpen D u

def LimitPoint (D x : M) :=
  ∀ d, d ∈ D → x ∈ d → ∃ y, y ∈ d ∧ y ≠ x

def Local (A C D : M) (R : M → M → Prop) :=
  ∀ a b, a ∈ A → b ∈ C → R a b → ∀ d, d ∈ D → b ∈ d →
  ∃ e, e ∈ D ∧ a ∈ e ∧ ∀ x y, x ∈ A → y ∈ C → R x y → x ∈ e → y ∈ d

variable {X D T x : M}

theorem Generates.basic (h : Generates X D T) (b : Basis X D) {d : M} (m : d ∈ D) :
    d ∈ T := (h d).mpr ⟨b.subsets _ m,fun _ t => ⟨_,m,t,fun _ z => z⟩⟩

theorem Generates.t2 (h : Generates X D T) (b : Basis X D) (s : Hausdorff X D) :
    Hausdorff X T := by
  intro x y mx my n
  obtain ⟨u,v,du,dv,a,c,k⟩ := s x y mx my n
  exact ⟨u,v,h.basic b du,h.basic b dv,a,c,k⟩

theorem Generates.nondiscrete (h : Generates X D T) (z : ZFC M)
    (m : x ∈ X) (k : LimitPoint D x) : ¬ Discrete X T := by
  obtain ⟨u,hu⟩ := z.pair x x
  have singleton (y : M) : y ∈ u ↔ y = x := (hu y).trans or_self_iff
  intro all
  have sub : IsSub u X := by
    intro y a
    exact ((singleton y).mp a).symm ▸ m
  obtain ⟨d,hd,t,r⟩ := ((h _).mp (all u sub)).2 x ((singleton x).mpr rfl)
  obtain ⟨y,g,n⟩ := k d hd t
  exact n ((singleton y).mp (r y g))

end Sets
