import TorontoIndependence.Forcing.TMatchHS
import TorontoIndependence.Forcing.TPaintHS
import TorontoIndependence.Forcing.TLimit
import TorontoIndependence.Forcing.TStart

/-!
# One whole successor stage

A selected large subspace is processed by the bit layer followed by
the matching layer. The new permutation maps the actual ordinal points
to the selected ones and its inverse covers them densely.
-/

open Set Function TorontoRanks TT.Q TT.Pt TorontoExtension
namespace TT
variable {I : Type 1} {S : Set I} {i : I} {T : Scene I} {Y : Subname I}

structure Carries (g : Move I) (Y : Subname I) : Prop where
  into : ∀ (p : Q I) a, ∃ q ≥ p, ∃ b, Holds q (fun s => g s (root a)) (root b) ∧
    Holds q (Y b) true
  back : ∀ (p : Q I) a, Holds p (Y a) true →
    ∃ q ≥ p, ∃ b, Holds q (fun s => (g s).symm (root a)) (root b)

theorem Pairing.carries (M : Pairing I) : Carries M.go M.Y := by
  constructor
  · intro p a
    obtain ⟨q,pq,y,e⟩ := M.total p false (root a) (on_root _ _)
    obtain ⟨eq,yes⟩ := M.targets e
    exact ⟨q,pq,y.ord,fun _ le => (M.eval (e.mono (M.graph_mono le))).trans eq,yes⟩
  · intro p a yes
    obtain ⟨q,pq,y,e⟩ := M.total p true (root a) (on_root _ _)
    have eq := M.sources e (yes.mono pq)
    exact ⟨q,pq,y.ord,fun _ le => (M.eval (e.mono (M.graph_mono le))).trans eq⟩

theorem realize (room : Room I) (h : Space S (layers S) T) (fresh : i ∉ S)
    (hy : Large (layers S) Y) :
    ∃ U, Space (insert i S) (layers (insert i S)) U ∧ Ext T U ∧
      Transports S (layers S) T (insert i S) U ∧ ∃ g ∈ U.moves, Carries g Y := by
  classical
  let N := insert i S
  let D := insert (dye i) (layers S)
  let W := Paint.copy S i T
  have off : dye i ∉ layers S := fun e => fresh (layer_mem.mp e)
  have no : jump i ∉ D := by
    simp [jump,D,dye,fresh]
  have hw : Space N D W := Paint.space h fresh off
  have large : ∀ d, Large (layers S) (side Y d) := by
    rintro (_|_)
    · exact Large.whole _
    · exact hy
  choose c part using (fun d => Paint.blocks room h fresh off hw (large d))
  choose n num using fun d => Numbering.exists_num (part d)
  let M : Pairing I := ⟨N,D,i,W,Y,c,n,hw,no,part,num⟩
  refine ⟨M.next,?_,(Paint.old _ _ _).trans M.previous,?_,M.go,M.new_move false,M.carries⟩
  · rw [layers_insert]
    exact M.space
  · exact (Paint.transport h fresh off).trans M.transport (subset_insert _ _) Subset.rfl
      (subset_insert _ _)

variable [LinearOrder I] [WellFoundedLT I]
variable {A : Scene I} {V : I → Scene I}

structure Completed (A : Scene I) (V : I → Scene I) (Y : I → Subname I) (i : I) : Prop where
  good : Space (Iic i) (layers (Iic i)) (V i)
  grows : Ext (joinStages A V (Iio i)) (V i)
  pass : ∀ D, Down D → D ⊆ Iio i →
    Transports D (layers D) (joinStages A V D) (Iic i) (V i)
  carries : ∃ g ∈ (V i).moves, Carries g (Y i)

omit [WellFoundedLT I] in
theorem history {Y : I → Subname I} (start : Space ∅ (layers ∅) A)
    (ds : Down S) (done : ∀ i ∈ S, Completed A V Y i) : History A V S :=
  ⟨start,ds,fun _ h => (done _ h).good,fun _ h => (done _ h).grows,
    fun _ h => (done _ h).pass⟩

theorem build (room : Room I) (start : Space ∅ (layers ∅) A)
    (Y : I → Subname I) (large : ∀ i, Large (layers (Iio i)) (Y i)) :
    ∃ V : I → Scene I, ∀ i, Completed A V Y i := by
  classical
  let valid := fun i (T U : Scene I) =>
    Space (Iic i) (layers (Iic i)) U ∧ Ext T U ∧
      Transports (Iio i) (layers (Iio i)) T (Iic i) U ∧ ∃ g ∈ U.moves, Carries g (Y i)
  have ex : ∀ i T, ∃ U, Space (Iio i) (layers (Iio i)) T → valid i T U := by
    intro i T
    by_cases ok : Space (Iio i) (layers (Iio i)) T
    · obtain ⟨U,hU⟩ := realize room ok (i := i) (lt_irrefl i) (large i)
      rw [show insert i (Iio i) = Iic i by ext j; exact le_iff_eq_or_lt.symm] at hU
      exact ⟨U,fun _ => hU⟩
    · exact ⟨T,fun h => (ok h).elim⟩
  choose stage good using ex
  let prev := fun (i : I) (f : ∀ j, j < i → Scene I) j => if h : j < i then f j h else A
  let step := fun (i : I) (f : ∀ j, j < i → Scene I) => stage i (joinStages A (prev i f) (Iio i))
  let V := wellFounded_lt.fix (C := fun _ : I => Scene I) step
  have eq : ∀ i, V i = stage i (joinStages A V (Iio i)) := by
    intro i
    have e : V i = step i (fun j _ => V j) := wellFounded_lt.fix_eq _ _
    have same : EqOn (prev i (fun j _ => V j)) V (Iio i) := fun _ h => dif_pos h
    exact e.trans (congrArg _ (join_congr same))
  refine ⟨V,?_⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have old := history (V := V) (Y := Y) start (down_iio i) (fun j hj => ih j hj)
    have stepOk : valid i (joinStages A V (Iio i)) (V i) := by
      rw [eq i]
      exact good _ _ old.joined
    obtain ⟨space,grows,tr,carries⟩ := stepOk
    exact ⟨space,grows,fun D d sub => (old.transport d sub).trans tr sub Iio_subset_Iic_self
      (layers_mono sub),carries⟩

end TT
