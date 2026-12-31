import TorontoIndependence.Models.ZEncode

/-!
# Equinumerosity and actual small-type bijections
-/
namespace Sets.Code
open Function Cardinal
universe u
noncomputable section
variable {X Y g : ZFSet.{u}} {I K : Type u} (e : Code X I) (d : Code Y K)

def graph (f : I ≃ K) := ZFSet.range fun i => ZFSet.pair (e.val i) (d.val (f i))

theorem graph_edge (f : I ≃ K) (x y : ZFSet.{u}) :
    Edge (e.graph d f) x y ↔ ∃ i, e.val i = x ∧ d.val (f i) = y := by
  rw [edge_iff,graph,ZFSet.mem_range]
  exact exists_congr fun _ => ZFSet.pair_inj

theorem edge (f : I ≃ K) (i : I) : Edge (e.graph d f) (e.val i) (d.val (f i)) :=
  (e.graph_edge d f _ _).mpr ⟨i,rfl,rfl⟩

theorem encode (f : I ≃ K) : Bijection X Y (e.graph d f) := by
  constructor
  · intro z m
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp m
    exact ⟨_,_,e.inside i,d.inside (f i),ordered_iff.mpr rfl⟩
  · intro x m
    obtain ⟨i,rfl⟩ := (e.enumerate _).mp m
    exact ⟨_,d.inside (f i),e.edge d f i⟩
  · intro y m
    obtain ⟨j,rfl⟩ := (d.enumerate _).mp m
    obtain ⟨i,rfl⟩ := f.surjective j
    exact ⟨_,e.inside i,e.edge d f i⟩
  · intro x y z h k
    obtain ⟨i,rfl,rfl⟩ := (e.graph_edge d f x y).mp h
    obtain ⟨j,u,rfl⟩ := (e.graph_edge d f _ z).mp k
    rw [e.inj u]
  · intro x y z h k
    obtain ⟨i,rfl,rfl⟩ := (e.graph_edge d f x z).mp h
    obtain ⟨j,rfl,v⟩ := (e.graph_edge d f y _).mp k
    rw [f.injective (d.inj v)]

theorem decode (b : Bijection X Y g) :
    ∃ f : I ≃ K, ∀ i, Edge g (e.val i) (d.val (f i)) := by
  have ex : ∀ i, ∃ j, Edge g (e.val i) (d.val j) := by
    intro i
    obtain ⟨y,m,w⟩ := b.total _ (e.inside i)
    obtain ⟨j,rfl⟩ := (d.enumerate _).mp m
    exact ⟨j,w⟩
  choose f h using ex
  have inj : Injective f := by
    intro i j k
    have t := h i
    rw [k] at t
    exact e.inj (b.injective _ _ _ t (h j))
  have sur : Surjective f := by
    intro j
    obtain ⟨x,m,w⟩ := b.onto _ (d.inside j)
    obtain ⟨i,rfl⟩ := (e.enumerate _).mp m
    exact ⟨i,d.inj (b.function _ _ _ (h i) w)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,h⟩

include e d in
theorem equal_size : Equinumerous X Y ↔ #K = #I := by
  constructor
  · rintro ⟨g,b⟩
    obtain ⟨f,_⟩ := e.decode d b
    exact Cardinal.eq.mpr ⟨f.symm⟩
  · intro k
    obtain ⟨f⟩ := Cardinal.eq.mp k.symm
    exact ⟨_,e.encode d f⟩

end
end Sets.Code
