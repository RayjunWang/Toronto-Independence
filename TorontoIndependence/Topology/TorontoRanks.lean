import TorontoIndependence.Topology.TorontoExtension
import Mathlib.SetTheory.Cardinal.Regular
open Set Ordinal Cardinal Filter Topology TorontoExtension
open scoped Ordinal
universe u v

/-!
# Ambient ranks in the Toronto construction

We use an ordinal key witnessing right separation of the distinguished
subset Y. Nonmembers may all receive one key above all the keys of Y.
The rank of an ambient point is defined by recursion on the key using
only lower keys from Y. The code of an exterior block is supplied separately.
-/
namespace TorontoRanks

abbrev O := Ordinal.{0}
abbrev Rk := Iio (ω₁ : O)

variable {X : Type u} {Z : Type v}

theorem bound {s : Set X} (hs : s.Countable) (f : X → Rk) :
    ∃ b : Rk, ∀ x ∈ s, f x < b := by
  have := hs.to_subtype
  let g := fun x : s => Order.succ (f x).val
  refine ⟨⟨⨆ i, g i, Ordinal.iSup_lt_omega_one (fun i =>
    (isSuccLimit_omega _).succ_lt (f i).2)⟩,?_⟩
  intro x hx
  change (f x).val < ⨆ i, g i
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup g ⟨x,hx⟩)

variable [TopologicalSpace X] {Y : Set X} {r : X → Rk}

structure Ranks (Y : Set X) (r : X → Rk) : Prop where
  upper : ∀ a, {x | x ∈ Y → x ≠ a → r x < r a} ∈ 𝓝 a
  lower : ∀ a b, b < r a → ∀ U ∈ 𝓝 a, ∃ x ∈ U, x ∈ Y ∧ x ≠ a ∧ b ≤ r x

def level (Y : Set X) (r : X → Rk) (b : Rk) := {x | x ∈ Y ∧ r x = b}

def SmallNear (Y : Set X) := ∀ a, ∃ U ∈ 𝓝 a, (U ∩ Y).Countable

def RightSeparated (Y : Set X) (key : X → O) :=
  ∀ a, {x | x ∈ Y → x ≠ a → key x < key a} ∈ 𝓝 a

section Recursion

variable (Y) (key : X → O)

def candidates (a : X) (prev : ∀ x, key x < key a → Rk) :=
  {b : Rk | {x | x ∈ Y → x ≠ a → ∀ h : key x < key a, prev x h < b} ∈ 𝓝 a}

theorem exists_candidate (small : SmallNear Y) (a : X)
    (prev : ∀ x, key x < key a → Rk) : (candidates Y key a prev).Nonempty := by
  classical
  obtain ⟨U,hu,ct⟩ := small a
  let f := fun x => if h : key x < key a then prev x h else (⟨0,omega_pos _⟩ : Rk)
  obtain ⟨b,hb⟩ := bound ct f
  refine ⟨b,mem_of_superset hu ?_⟩
  intro x hx hy _ h
  simpa [f,h] using hb x ⟨hx,hy⟩

noncomputable def body (small : SmallNear Y) (a : X)
    (prev : ∀ x, key x < key a → Rk) : Rk :=
  wellFounded_lt.min (candidates Y key a prev) (exists_candidate Y key small a prev)

theorem construct (small : SmallNear Y) (sep : RightSeparated Y key) :
    ∃ r : X → Rk, Ranks Y r := by
  let wf : WellFounded (fun x a => key x < key a) := InvImage.wf key wellFounded_lt
  let r := wf.fix (C := fun _ => Rk) (body Y key small)
  have rule : ∀ a, r a = body Y key small a (fun x _ => r x) :=
    fun a => wf.fix_eq _ _
  refine ⟨r,?_,?_⟩
  · intro a
    have good : r a ∈ candidates Y key a (fun x _ => r x) := by
      rw [rule a]
      exact wellFounded_lt.min_mem _ _
    apply mem_of_superset (inter_mem (sep a) good)
    intro x hx hy ne
    exact hx.2 hy ne (hx.1 hy ne)
  · intro a b h U hu
    by_contra fail
    have ok : b ∈ candidates Y key a (fun x _ => r x) := by
      apply mem_of_superset hu
      intro x hx hy ne _
      exact lt_of_not_ge (fun le => fail ⟨x,hx,hy,ne,le⟩)
    rw [rule] at h
    exact (wellFounded_lt.min_le ok).not_gt h
end Recursion


theorem Ranks.level_countable (hr : Ranks Y r)
    (spread : ∀ A : Set X, (∀ a ∈ A, ∃ U ∈ 𝓝 a, ∀ x ∈ U, x ∈ A → x = a) → A.Countable)
    (b : Rk) : (level Y r b).Countable := by
  apply spread
  intro a ha
  refine ⟨_,hr.upper a,?_⟩
  intro x hx hxb
  by_contra ne
  exact (hx hxb.1 ne).ne (hxb.2.trans ha.2.symm)

omit [TopologicalSpace X] in
theorem unbounded (big : ¬ Y.Countable) (ct : ∀ b, (level Y r b).Countable)
    (b : Rk) : ∃ x ∈ Y, b < r x := by
  have small : Countable (Iio (Order.succ b.val)) := by
    rw [← mk_le_aleph0_iff,Cardinal.mk_Iio_ordinal,lift_le_aleph0]
    exact lt_aleph_one_iff.mp (lt_omega_iff_card_lt.mp ((isSuccLimit_omega _).succ_lt b.2))
  have sm : {d : Rk | d ≤ b}.Countable := by
    apply ((Set.countable_coe_iff.mp small).preimage
      (Subtype.val_injective (p := fun x => x ∈ Rk))).mono
    intro d hd
    exact (show d.val ≤ b.val from hd).trans_lt (Order.lt_succ _)
  by_contra fail
  apply big
  apply (sm.biUnion (t := fun d _ => level Y r d) (fun d _ => ct d)).mono
  exact fun x hx => mem_iUnion₂.mpr ⟨r x,le_of_not_gt (fun lt => fail ⟨x,hx,lt⟩),hx,rfl⟩

variable [T1Space X]

theorem Ranks.local_upper (hr : Ranks Y r) (a : X) :
    {x | r x ≤ r a} ∈ 𝓝 a := by
  obtain ⟨U,sub,ho,ha⟩ := mem_nhds_iff.mp (hr.upper a)
  apply mem_of_superset (ho.mem_nhds ha)
  intro x hx
  change r x ≤ r a
  by_cases he : x = a
  · exact he ▸ le_rfl
  refine le_of_not_gt fun lt => ?_
  obtain ⟨y,⟨hy,ny⟩,hY,_,ry⟩ :=
    hr.lower x _ lt _ (inter_mem (ho.mem_nhds hx) (compl_singleton_mem_nhds he))
  exact ry.not_gt (sub hy hY ny)

/-- Every lower level meets the given neighborhood off any finite set.
The argument first finds a sufficiently high point in the open set
remaining after deleting the reference point, then minimizes rank there. -/
theorem Ranks.hit (hr : Ranks Y r) (a : X) {b : Rk} (lt : b < r a)
    {U : Set X} (hU : U ∈ 𝓝 a) {F : Set X} (ff : F.Finite) :
    ∃ x ∈ U, x ∈ level Y r b ∧ x ∉ F ∧ x ≠ a := by
  obtain ⟨V,sub,ho,ha⟩ := mem_nhds_iff.mp hU
  let W := V \ (F \ {a})
  have hw : IsOpen W := ho.sdiff (ff.sdiff.isClosed)
  have hm : a ∈ W := ⟨ha,fun h => h.2 rfl⟩
  let S := {x | x ∈ W ∧ x ≠ a ∧ x ∈ Y ∧ b ≤ r x}
  have ne : (r '' S).Nonempty := by
    obtain ⟨x,hx,hy,nx,rx⟩ := hr.lower a b lt _ (hw.mem_nhds hm)
    exact ⟨r x,x,⟨hx,nx,hy,rx⟩,rfl⟩
  obtain ⟨x,⟨hx,nx,hy,rx⟩,eq⟩ := wellFounded_lt.min_mem _ ne
  refine ⟨x,sub hx.1,⟨hy,le_antisymm ?_ rx⟩,fun h => hx.2 ⟨h,nx⟩,nx⟩
  by_contra! less
  have hn := inter_mem (inter_mem (hw.mem_nhds hx) (compl_singleton_mem_nhds nx)) (hr.upper x)
  obtain ⟨y,⟨⟨yw,ny⟩,up⟩,yY,neq,ry⟩ := hr.lower x b less _ hn
  have hmem : r y ∈ r '' S := ⟨y,⟨yw,ny,yY,ry⟩,rfl⟩
  exact (wellFounded_lt.min_le hmem).not_gt ((up yY neq).trans_eq eq)

theorem Ranks.thick (hr : Ranks Y r) (a : X) {b : Rk} (lt : b < r a)
    {U : Set X} (hU : U ∈ 𝓝 a) : (U ∩ level Y r b).Infinite := by
  intro fin
  obtain ⟨x,hx,hb,nx,_⟩ := hr.hit a lt hU fin
  exact nx ⟨hx,hb⟩

theorem Ranks.all_levels (hr : Ranks Y r)
    (big : ¬ Y.Countable) (ct : ∀ b, (level Y r b).Countable)
    (b : Rk) : (level Y r b).Infinite := by
  obtain ⟨x,_,lt⟩ := unbounded big ct b
  exact (hr.thick x lt univ_mem).mono inter_subset_right


theorem Ranks.near_fiber (hr : Ranks Y r) (a : X) {b : Rk} (le : b ≤ r a) :
    a ∈ closure {x | r x = b} := by
  rcases le.eq_or_lt with he|lt
  · exact subset_closure he.symm
  · refine mem_closure_iff_nhds.mpr fun U hu => ?_
    obtain ⟨x,hx,hb,_⟩ := hr.hit a lt hu finite_empty
    exact ⟨x,hx,hb.2⟩

/-- The old one-coordinate instance of C, with no inequalities required. -/
theorem Ranks.approx (hr : Ranks Y r) (H : Set (X ≃ X)) (a : X) {b : Rk} (lt : b < r a) :
    Approx H {d : Unit → X | d () ∈ level Y r b} (fun _ => a) (fun _ => ()) := by
  intro W hw F ff _ _ _
  obtain ⟨x,hx,hb,nx,_⟩ := hr.hit a lt (hw ()) ff
  refine ⟨fun _ => x,hb,?_,?_⟩
  · rintro ⟨⟩
    exact ⟨hx,nx⟩
  · intro _ _ ne
    exact (ne rfl).elim

omit [T1Space X] in
/-- A continuous projection and preservation of the one-coordinate tests
suffice for the same ranks at all copies, including exterior points. -/
theorem Ranks.lift [TopologicalSpace Z] [T1Space Z]
    (hr : Ranks Y r) {π : Z → X} (cont : Continuous π) {o : X → Z}
    (proj : ∀ x, π (o x) = x) (H : Set (Z ≃ Z))
    (approx : ∀ a : Z, ∀ b < r (π a),
      Approx H {d : Unit → Z | d () ∈ o '' level Y r b} (fun _ => a) (fun _ => ())) :
    Ranks (o '' Y) (r ∘ π) := by
  constructor
  · intro a
    have h : {v | π v ∈ Y → π v ≠ π a → r (π v) < r (π a)} ∈ 𝓝 a :=
      cont.continuousAt.preimage_mem_nhds (hr.upper (π a))
    have e : {v | v = o (π a) → v = a} ∈ 𝓝 a := by
      by_cases eq : a = o (π a)
      · exact mem_of_superset univ_mem (fun v _ hv => hv.trans eq.symm)
      · exact mem_of_superset (compl_singleton_mem_nhds eq)
          (fun v nv hv => (nv hv).elim)
    apply mem_of_superset (inter_mem h e)
    rintro _ ⟨up,same⟩ ⟨y,hy,rfl⟩ ne
    refine up ((proj y).symm ▸ hy) ?_
    intro eq
    exact ne (same (congrArg o ((proj y).symm.trans eq)))
  · intro a b lt U hu
    obtain ⟨d,hd,hit,_⟩ := approx a b lt (fun _ => U) (fun _ => hu)
      {a} (finite_singleton _) ∅ finite_empty (empty_subset _)
    obtain ⟨y,hy,eq⟩ := hd
    refine ⟨d (), (hit ()).1, ⟨y,hy.1,eq⟩,(hit ()).2,?_⟩
    rw [Function.comp_apply,← eq,proj,hy.2]

/-- Reduction from an exterior partition with the stated density to the
input of the simultaneous matching lemma. -/
theorem Ranks.side {Λ : Type*} (hr : Ranks Y r) (block : X → Option Λ)
    (flag : ∀ x, block x = none ↔ x ∈ Y)
    (ext : ∀ a b, b ≤ r a → ∀ i : Λ, ∀ U ∈ 𝓝 a,
       {x | x ∈ U ∧ r x = b ∧ block x = some i}.Infinite) :
    Side (fun x => (r x,block x)) := by
  constructor
  · intro a
    refine mem_of_superset (inter_mem (hr.upper a) (hr.local_upper a)) ?_
    intro x hx ne
    change if block x = none then r x < r a else r x ≤ r a
    split
    · next eq => exact hx.1 ((flag x).mp eq) ne
    · exact hx.2
  · rintro a ⟨b,_|i⟩ f U hu
    · apply (hr.thick a (b := b) f hu).mono
      intro x hx
      exact ⟨hx.1,Prod.ext hx.2.2 ((flag x).mpr hx.2.1)⟩
    · have le : b ≤ r a := by simpa [fits] using f
      exact (ext a b le i U hu).mono (fun x hx => ⟨hx.1,Prod.ext hx.2.1 hx.2.2⟩)

end TorontoRanks
