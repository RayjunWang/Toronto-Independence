import TorontoIndependence.Models.PTrace

/-!
# The diagonal subspace in L

The omitted points are specified by a first-order formula. At the
label x of a trace we test the point r(x). If any homeomorphic copy
with that trace contains r(x), the diagonal subspace omits it.
-/
namespace Inner
open Sets Text
noncomputable section
variable {X T I N l r P j f k : K}

def Hit (X T j f r z : K) :=
  ∃ D h : K, IsSub D X ∧ Homeomorphism X D T h ∧ z ∈ D ∧
    ∃ C x : K, Trace j h C ∧ Edge f C x ∧ Edge r x z

def hitFormula {α : Type} (X T j f r z : α) : Sets.L.Formula α :=
  both fun a D h => sub D (a X) ⊓ (homeomorphism (a X) D (a T) h ⊓ (belongs (a z) D ⊓
    (both fun b C x => traceFormula (b (a j)) (b h) C ⊓
      (edge (b (a f)) C x ⊓ edge (b (a r)) x (b (a z))))))

@[simp] theorem hit_read {α : Type} {v : α → K} {A B i g s y : α} :
    (hitFormula A B i g s y).Realize v ↔ Hit (v A) (v B) (v i) (v g) (v s) (v y) := by
  simp [hitFormula,both,Hit]

theorem diagonal (X T j f r : K) :
    ∃ Y : K, ∀ z : K, z ∈ Y ↔ z ∈ X ∧ ¬ Hit X T j f r z := by
  apply cut X ![X,T,j,f,r] (fun a z =>
    (hitFormula (a 0) (a 1) (a 2) (a 3) (a 4) z).not)
  intro z
  simp

theorem obstruction (t : Sets.Topology X T) (s : Hausdorff X T)
    (i : Isolates I X T) (d : Dense I X T)
    (n : IsSub N X) (avoid : ∀ z, z ∈ N → z ∉ I)
    (left : Inj l X N) (right : Inj r X N) (dis : ∀ x y z, Edge l x z → ¬ Edge r y z)
    (power : ∀ z, z ∈ P ↔ IsSub z k) (code : Inj j (prod I I) k) (tag : Inj f P X) :
    ¬ TorontoSpace X T := by
  intro tor
  obtain ⟨Y,a⟩ := diagonal X T j f r
  have sub : IsSub Y X := fun z m => ((a z).mp m).1
  have incl : IsSub I Y := by
    intro z m
    apply (a z).mpr
    refine ⟨((i z).mp m).1,?_⟩
    rintro ⟨_,_,_,_,_,_,_,_,_,e⟩
    exact avoid z (right.mem e).2 m
  have size : Le X Y := by
    apply codomain left
    intro x z e
    apply (a z).mpr
    refine ⟨n z (left.mem e).2,?_⟩
    rintro ⟨_,_,_,_,_,_,_,_,_,u⟩
    exact dis _ _ _ e u
  obtain ⟨g,b⟩ := tor Y sub (full sub size)
  obtain ⟨C,subC,q⟩ := trace_exists code g
  obtain ⟨x,m,label⟩ := tag.get ((power C).mpr subC)
  obtain ⟨z,u,w⟩ := right.get m
  have no : z ∉ Y := fun v => ((a z).mp v).2 ⟨Y,g,sub,b,v,C,x,q,label,w⟩
  have hit : Hit X T j f r z := by
    by_contra h
    exact no ((a z).mpr ⟨n z u,h⟩)
  obtain ⟨D,h,sd,c,p,W,y,q',label',w'⟩ := hit
  have xy := right.inj_eq w w'
  subst y
  have cw := tag.inj_eq label label'
  subst W
  exact no (trace_range t s i d incl b c sub sd code q q' z p)

theorem affirmative : Assertion K := by
  intro X T t s c
  by_cases a : (Mem X).Finite
  · exact finite_discrete t s a
  have h : Big X := a
  by_contra n
  obtain ⟨I,i⟩ := isolated_set X T
  have d := dense_isolated t s c h i
  have l := isolated_small t c n i
  have big := dense_big t s h d (fun x m => ((i x).mp m).1)
  obtain ⟨N,L,R,sub,avoid,hl,hr,dis⟩ := parallel h l
  obtain ⟨k,P,j,f,power,code,tag⟩ := code_space big l
  exact obstruction t s i d sub avoid hl hr dis power code tag c

end
end Inner
