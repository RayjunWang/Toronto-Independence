import TorontoIndependence.Models.PGraphs

/-!
# Isolated points and open sets in the constructible model

We do not assume that an arbitrary external union is open. Every
family of open sets used with the union axiom is first formed in L.
-/
namespace Inner
open Sets Text
noncomputable section
variable {X Y T I A : K} {x y u : K}

def Iso (X T x : K) := x ∈ X ∧
  ∃ u : K, u ∈ T ∧ x ∈ u ∧ ∀ y : K, y ∈ X → y ∈ u → y = x

def Near (I T x : K) := ∀ u : K, u ∈ T → x ∈ u → ∃ y : K, y ∈ I ∧ y ∈ u

def Dense (I X T : K) := ∀ x : K, x ∈ X → Near I T x

def Isolates (I X T : K) := ∀ x : K, x ∈ I ↔ Iso X T x

theorem isolated_set (X T : K) : ∃ I, Isolates I X T := by
  apply cut X ![T,X] (fun l x => ex fun r u =>
    belongs u (r (l 0)) ⊓ (belongs (r x) u ⊓ (uni fun s y =>
      belongs y (s (r (l 1))) ⟶ₛ belongs y (s u) ⟶ₛ same y (s (r x)))))
  intro z
  simp

theorem closure_set (X I T : K) : ∃ A : K, ∀ x : K, x ∈ A ↔ x ∈ X ∧ Near I T x := by
  apply cut X ![T,I] (fun l x => uni fun r u => belongs u (r (l 0)) ⟶ₛ
    belongs (r x) u ⟶ₛ ex (fun s y => belongs y (s (r (l 1))) ⊓ belongs y (s u)))
  intro z
  simp [Near]

theorem difference (X A : K) : ∃ Y : K, ∀ x : K, x ∈ Y ↔ x ∈ X ∧ x ∉ A := by
  apply cut X (fun _ : Unit => A) (fun l x => (belongs x (l ())).not)
  intro z
  simp

theorem local_open (t : Sets.Topology X T) (u : K)
    (h : ∀ x : K, x ∈ u → ∃ v : K, v ∈ T ∧ x ∈ v ∧ IsSub v u) : u ∈ T := by
  obtain ⟨F,m⟩ := cut T (fun _ : Unit => u) (fun l v => sub v (l ())) (fun v => IsSub v u)
    (by intro v; simp)
  obtain ⟨w,n,k⟩ := t.union F (fun z a => ((m z).mp a).1)
  have eq : w = u := by
    apply ext
    intro x
    rw [k]
    constructor
    · rintro ⟨a,v,p⟩
      exact ((m a).mp v).2 x p
    · intro p
      obtain ⟨v,a,b,c⟩ := h _ p
      exact ⟨v,(m v).mpr ⟨a,c⟩,b⟩
  exact eq ▸ n

theorem discrete_of_isolated (t : Sets.Topology X T) (h : ∀ x, x ∈ X → Iso X T x) :
    Sets.Discrete X T := by
  intro a s
  apply local_open t
  intro x m
  obtain ⟨_,v,n,j,k⟩ := h x (s x m)
  exact ⟨v,n,j,fun y i => (k y (t.subsets _ n y i) i).symm ▸ m⟩

theorem avoid_finite (t : Sets.Topology X T) (s : Hausdorff X T) (m : x ∈ X)
    (A : Set K) (k : A.Finite) (h : A ⊆ Mem X) (n : x ∉ A) :
    ∃ u : K, u ∈ T ∧ x ∈ u ∧ ∀ y ∈ A, y ∉ u := by
  induction A, k using Set.Finite.induction_on with
  | empty => exact ⟨X,t.full,m,by simp⟩
  | @insert y A _ _ i =>
    obtain ⟨u,a,b,c⟩ := i (Set.Subset.trans (Set.subset_insert y A) h)
      (fun w => n (Set.mem_insert_of_mem y w))
    obtain ⟨v,w,r,_,f,g,d⟩ := s x y m (h (Set.mem_insert _ _))
      (fun e => n (Set.mem_insert_iff.mpr (Or.inl e)))
    obtain ⟨z,q,p⟩ := t.inter _ _ a r
    refine ⟨z,q,(p x).mpr ⟨b,f⟩,?_⟩
    intro j u k
    rcases Set.mem_insert_iff.mp u with e|l
    · subst j
      exact d _ ((p _).mp k).2 g
    · exact c _ l ((p _).mp k).1

theorem finite_discrete (t : Sets.Topology X T) (s : Hausdorff X T) (h : (Mem X).Finite) :
    Sets.Discrete X T := by
  apply discrete_of_isolated t
  intro x m
  obtain ⟨u,d,b,c⟩ := avoid_finite t s m (Mem X \ {x}) h.sdiff
    Set.sdiff_subset (fun k => k.2 rfl)
  refine ⟨m,u,d,b,?_⟩
  intro y ym yu
  by_contra e
  exact c y ⟨ym,e⟩ yu

theorem dense_big (t : Sets.Topology X T) (s : Hausdorff X T) (h : Big X)
    (d : Dense I X T) (i : IsSub I X) : Big I := by
  intro fin
  have eq : Mem X ⊆ Mem I := by
    intro x m
    by_contra n
    obtain ⟨u,a,b,c⟩ := avoid_finite t s m (Mem I) fin (fun {_} => i _) n
    obtain ⟨y,v,w⟩ := d x m u a b
    exact c y v w
  exact h (fin.subset eq)

end
end Inner
