import TorontoIndependence.Forcing.TRead

/-!
# The interpretation theorem

Pass from cone decisions to a genuine bijection on the actual points.
It suffices to know the values of a permutation on those points and
of its inverse on the named set. No generic objects are postulated.
-/
open Set Function TorontoRanks TT.Q TT.Pt TorontoNames Cardinal Toronto
namespace TT
variable {I : Type 1} {G : Set (Q I)} {B : Set (Test I)} {P : Book I}
variable {L : Listing I} {g : Move I}

def Takes (G : Set (Q I)) (g : Move I) (a b : Rk) :=
  Know G (fun p => g p (root a) = root b)

theorem Duties.to_named (h : Duties B P (Hits G)) (dir : DirectedOn (· ≤ ·) G)
    (pair : (L,g) ∈ P) (size : #(Named G L) = #Rk) (a : Rk) :
    ∃ b : Named G L, Takes G g a b.val := by
  obtain ⟨p,hp,k⟩ := h.forward _ _ pair a
  obtain ⟨b,y,e⟩ := k.resolve_left (unblocked dir size hp)
  exact ⟨⟨b,p,hp,y⟩,p,hp,e⟩

theorem Duties.from_named (h : Duties B P (Hits G)) (dir : DirectedOn (· ≤ ·) G)
    (pair : (L,g) ∈ P) (size : #(Named G L) = #Rk) (b : Named G L) :
    ∃ a, Takes G g a b.val := by
  obtain ⟨p,hp,k⟩ := h.backward _ _ pair b.val
  obtain ⟨q,hq,y⟩ := b.property
  obtain ⟨r,_,pr,qr⟩ := dir p hp q hq
  obtain ⟨a,e⟩ := (k.resolve_left (unblocked dir size hp)).resolve_left
    (fun no => no _ pr (y.mono qr))
  exact ⟨a,p,hp,fun s ps => (Equiv.eq_symm_apply _).mp (e s ps).symm⟩

theorem Duties.equiv (h : Duties B P (Hits G)) (dir : DirectedOn (· ≤ ·) G)
    (pair : (L,g) ∈ P) (size : #(Named G L) = #Rk) :
    ∃ e : Rk ≃ Named G L, ∀ a, Takes G g a (e a).val := by
  choose f hf using h.to_named dir pair size
  have inj : Injective f := by
    intro a b eq
    apply (Know.together (hf a) (hf b) dir).apply
    intro p e
    apply root_inj (I := I)
    apply (g p).injective
    exact e.1.trans ((congrArg (fun z : Named G L => root z.val) eq).trans e.2.symm)
  have sur : Surjective f := by
    intro b
    obtain ⟨a,e⟩ := h.from_named dir pair size b
    refine ⟨a,?_⟩
    apply (Know.together (hf a) e dir).apply
    exact fun _ k => Subtype.ext (root_inj (k.1.symm.trans k.2))
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩

theorem Duties.transport (h : Duties B P (Hits G)) (dir : DirectedOn (· ≤ ·) G)
    (pair : (L,g) ∈ P) {e : Rk ≃ Named G L} (he : ∀ a, Takes G g a (e a).val) :
    Translates (table G B) (Named G L) e := by
  constructor
  · intro i
    let j : B := ⟨_,h.preimages _ _ pair _ i.property⟩
    refine ⟨j,fun a => ?_⟩
    have both := (h.evaluation (e a).val i).together (h.evaluation a j) dir
    apply (Know.together (he a) both dir).apply
    intro p m
    have eq : j.val p (root a) = i.val p (root (e a).val) :=
      congrArg (i.val p) m.1
    exact m.2.1.symm.trans (eq.symm.trans m.2.2)
  · intro i
    let j : B := ⟨_,h.images _ _ pair _ i.property⟩
    refine ⟨j,fun a => ?_⟩
    have both := (h.evaluation a i).together (h.evaluation (e a).val j) dir
    apply (Know.together (he a) both dir).apply
    intro p m
    have eq : i.val p (root a) = j.val p (root (e a).val) :=
      congrArg (i.val p) ((Equiv.eq_symm_apply _).mpr m.1)
    exact m.2.1.symm.trans (eq.trans m.2.2)

theorem Duties.pattern (h : Duties B P (Hits G)) (dir : DirectedOn (· ≤ ·) G)
    (all : Exhausts G P) : Pattern (table G B) := by
  refine ⟨h.inj dir,h.limit dir,?_⟩
  intro A size
  obtain ⟨L,g,pair,rfl⟩ := all A size
  obtain ⟨e,he⟩ := h.equiv dir pair size
  exact ⟨e,h.transport dir pair he⟩

/-- This statement applies inside the extension, where the ground book
exhausts the full-size subsets and the filter hits the indicated dense sets. -/
theorem interpret (dir : DirectedOn (· ≤ ·) G) (jobs : Duties B P (Hits G))
    (all : Exhausts G P) :
    ∃ _ : TopologicalSpace Rk, T2Space Rk ∧ Nonempty (TorontoSpace Rk) ∧
      ¬ DiscreteTopology Rk :=
  (jobs.pattern dir all).result

end TT
