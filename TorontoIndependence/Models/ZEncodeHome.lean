import TorontoIndependence.Models.ZEncodeTop

/-!
# A homeomorphism onto the subtype in both encodings
-/
namespace Sets.Code.Matches
universe u
noncomputable section
variable {X T : ZFSet.{u}} {I : Type u} [TopologicalSpace I] {e : Code X I}
variable (h : e.Matches T) (t : Sets.Topology X T)
include h t

theorem t2 : Hausdorff X T ↔ T2Space I := by
  constructor
  · intro k
    apply (t2Space_iff I).mpr
    intro i j n
    obtain ⟨a,b,m,v,x,y,s⟩ := k _ _ (e.inside i) (e.inside j) (fun eq => n (e.inj eq))
    exact ⟨_,_,h.pull_open t m,h.pull_open t v,x,y,Set.disjoint_left.mpr fun _ => s _⟩
  · intro _ x y i j n
    obtain ⟨a,rfl⟩ := (e.enumerate _).mp i
    obtain ⟨b,rfl⟩ := (e.enumerate _).mp j
    obtain ⟨p,q,u,v,m,w,d⟩ := t2_separation (mt (congrArg e.val) n)
    refine ⟨_,_,(h p).mpr u,(h q).mpr v,e.mem_image.mpr m,e.mem_image.mpr w,?_⟩
    intro z r f
    obtain ⟨l,rfl⟩ := (e.enumerate z).mp (e.image_sub _ _ r)
    exact Set.disjoint_left.mp d (e.mem_image.mp r) (e.mem_image.mp f)

omit t in
theorem discrete : Discrete X T ↔ DiscreteTopology I := by
  constructor
  · intro d
    exact discreteTopology_iff_isOpen_singleton.mpr fun i => (h _).mp (d _ (e.image_sub {i}))
  · intro _ u s
    have k := (h (e.pull u)).mpr (isOpen_discrete _)
    rwa [e.image_pull s] at k

theorem encode_home {S : Set I} (f : I ≃ₜ S) :
    Homeomorphism X (e.image S) T (e.graph (e.onSet S) f.toEquiv) := by
  refine ⟨e.encode _ _,?_,?_⟩
  · intro v m
    let P := (Subtype.val : S → I) ⁻¹' e.pull v
    have op : IsOpen P := (h.pull_open t m).preimage continuous_subtype_val
    refine ⟨_,(h (f ⁻¹' P)).mpr (op.preimage f.continuous),?_⟩
    intro x y _ _ E
    obtain ⟨i,rfl,rfl⟩ := (e.graph_edge _ _ _ _).mp E
    exact e.mem_image
  · intro u m
    have op := (h.pull_open t m).preimage f.symm.continuous
    obtain ⟨V,o,k⟩ := isOpen_induced_iff.mp op
    refine ⟨e.image V,(h V).mpr o,?_⟩
    intro x y _ _ E
    obtain ⟨i,rfl,rfl⟩ := (e.graph_edge _ _ _ _).mp E
    change e.val i ∈ u ↔ e.val (f i).val ∈ e.image V
    rw [e.mem_image]
    change i ∈ e.pull u ↔ f i ∈ (Subtype.val : S → I) ⁻¹' V
    rw [k,Set.mem_preimage,f.symm_apply_apply]

theorem decode_home {S : Set I} {g : ZFSet.{u}} (b : Homeomorphism X (e.image S) T g) :
    Nonempty (I ≃ₜ S) := by
  obtain ⟨f,w⟩ := e.decode (e.onSet S) b.toBijection
  have toFun : Continuous f := by
    apply continuous_def.mpr
    intro V o
    obtain ⟨P,i,rfl⟩ := isOpen_induced_iff.mp o
    obtain ⟨u,m,k⟩ := b.continuous _ ((h _).mpr i)
    have eq : f ⁻¹' ((Subtype.val : S → I) ⁻¹' P) = e.pull u := by
      ext a
      have a' := k _ _ (e.inside a) ((e.onSet S).inside (f a)) (w a)
      exact (a'.trans e.mem_image).symm
    rw [eq]
    exact h.pull_open t m
  have invFun : Continuous f.symm := by
    apply continuous_def.mpr
    intro U o
    obtain ⟨v,m,k⟩ := b.openMap _ ((h _).mpr o)
    apply isOpen_induced_iff.mpr
    refine ⟨_,h.pull_open t m,?_⟩
    ext a
    have a' := k _ _ (e.inside (f.symm a)) ((e.onSet S).inside _) (w (f.symm a))
    rw [f.apply_symm_apply] at a'
    exact a'.symm.trans e.mem_image
  exact ⟨⟨f,toFun,invFun⟩⟩

theorem toronto : Sets.TorontoSpace X T ↔ Nonempty (Toronto.TorontoSpace I) := by
  constructor
  · intro k
    refine ⟨⟨fun {S} size => ?_⟩⟩
    apply Classical.choice
    obtain ⟨g,m⟩ := k _ (e.image_sub S) ((e.equal_size (e.onSet S)).mpr size)
    exact (h.decode_home t m).map Homeomorph.symm
  · rintro ⟨c⟩ Y s size
    let S := e.pull Y
    have eq : Y = e.image S := (e.image_pull s).symm
    rw [eq] at size ⊢
    have hom : S ≃ₜ I := c.toronto ((e.equal_size (e.onSet S)).mp size)
    exact ⟨_,h.encode_home t hom.symm⟩

end
end Sets.Code.Matches
