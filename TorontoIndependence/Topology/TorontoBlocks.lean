import TorontoIndependence.Topology.TorontoDense
import TorontoIndependence.Topology.TorontoHS
open Function Cardinal Set Topology Filter TorontoRanks TorontoHS TorontoExtension
universe u v w

/-!
# Reserving and completing the exterior blocks

Before the copy forcing we choose a countable dense family of old
points per value and one countably infinite set of labels per block.
In the extension the reserved sets are thick by the dense sets
TorontoDense.reserve_dense. We show how to distribute the remaining
points and obtain precisely the side and countability hypotheses used
in TorontoSuccessor.matching.
-/
namespace TorontoBlocks

structure Bands {L : Type v} (o : L) (B : L → Set L) : Prop where
  ct : ∀ i, (B i).Countable
  many : ∀ i, (B i).Infinite
  off : ∀ i, o ∉ B i
  uniq : ∀ {i j l}, l ∈ B i → l ∈ B j → i = j

theorem bands {L : Type v} (o : L) (inf : ℵ₀ ≤ #L) :
    ∃ B : L → Set L, Bands o B := by
  have le : #(L × ℕ) ≤ #L := by
    simp only [mk_prod,mk_nat,lift_aleph0,lift_uzero]
    exact mul_le_of_le inf le_rfl inf
  obtain ⟨f⟩ := (le_def _ _).mp le
  let g := fun i n => f (i,n)
  have inj : ∀ i, Injective (g i) :=
    fun _ _ _ he => (Prod.mk.inj (f.injective he)).2
  refine ⟨fun i => range (g i) \ {o},
    fun i => (countable_range _).mono sdiff_subset,
    fun i => (infinite_range_of_injective (inj i)).sdiff (finite_singleton _),
    fun _ h => h.2 rfl,?_⟩
  rintro i j l ⟨⟨n,rfl⟩,_⟩ ⟨⟨m,he⟩,_⟩
  exact (Prod.mk.inj (f.injective he.symm)).1

variable {X : Type u} {L : Type v} {Z : Type w}
variable {Y : Set X} {r : X → Rk} {o : L} {B : L → Set L}

theorem dense_tiers [TopologicalSpace X] [T1Space X]
    (hs : HS X) (hr : Ranks Y r) :
    ∃ T : Rk → Set X, (∀ b, (T b).Countable) ∧ (∀ b, ∀ x ∈ T b, r x = b) ∧
      ∀ a b, b ≤ r a → a ∈ closure (T b) := by
  choose T sub ct dense using fun b => hs {x | r x = b}
  refine ⟨T,ct,fun b _ hx => sub b hx,?_⟩
  exact fun a b le =>
    closure_minimal (dense b) isClosed_closure (hr.near_fiber a le)

def reserved (e : X × L ≃ Z) (T : Rk → Set X) (B : L → Set L) (b : Rk) (i : L) :=
  e '' ((T b) ×ˢ (B i))

structure Reservations (D : Set Z) (s : Z → Rk) (R : Rk → L → Set Z) : Prop where
  ct : ∀ b i, (R b i).Countable
  tier : ∀ b i, ∀ a ∈ R b i, s a = b ∧ a ∉ D
  uniq : ∀ {b i j a}, a ∈ R b i → a ∈ R b j → i = j

theorem reservations {T : Rk → Set X} (ct : ∀ b, (T b).Countable)
    (tier : ∀ b, ∀ x ∈ T b, r x = b) (band : Bands o B)
    (e : X × L ≃ Z) (Y : Set X) :
    Reservations ((fun x => e (x,o)) '' Y) (fun z => r (e.symm z).1) (reserved e T B) := by
  constructor
  · exact fun b i => ((ct b).prod (band.ct i)).image e
  · rintro b i _ ⟨⟨x,l⟩,⟨hx,hl⟩,rfl⟩
    refine ⟨by simpa using tier b x hx,?_⟩
    rintro ⟨y,_,he⟩
    have hh : o = l := (Prod.mk.inj (e.injective he)).2
    exact band.off i (hh.symm ▸ hl)
  · rintro b i j _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    obtain rfl := e.injective he
    exact band.uniq hp.2 hq.2



variable {D : Set Z} {s : Z → Rk} {R : Rk → L → Set Z}

/-- No new points are needed to complete the partition. An injection
of the ambient space into the label set suffices. -/
theorem complete (prep : Reservations D s R) (extra : Z ↪ L) :
    ∃ c : Z → Option L, (∀ x, c x = none ↔ x ∈ D) ∧
      (∀ b i, ∀ a ∈ R b i, c a = some i) ∧
      ∀ b i, {a | s a = b ∧ c a = some i}.Countable := by
  classical
  let f := fun a => if h : ∃ i, a ∈ R (s a) i then h.choose else extra a
  let c := fun a => if a ∈ D then none else some (f a)
  refine ⟨c,fun a => by simp [c],?_,?_⟩
  · intro b i a ha
    obtain ⟨eq,out⟩ := prep.tier b i a ha
    have hi : a ∈ R (s a) i := eq.symm ▸ ha
    have ex : ∃ j, a ∈ R (s a) j := ⟨i,hi⟩
    simp only [c,if_neg out,f,dif_pos ex]
    exact congrArg some (prep.uniq ex.choose_spec hi)
  · intro b i
    apply ((prep.ct b i).union ((countable_singleton i).preimage extra.injective)).mono
    rintro a ⟨rfl,hi⟩
    by_cases ha : a ∈ D
    · simp [c,ha] at hi
    have he : f a = i := by simpa [c,ha] using hi
    by_cases ex : ∃ j, a ∈ R (s a) j
    · left
      rw [← he]
      simp only [f,dif_pos ex]
      exact ex.choose_spec
    · right
      simpa [f,ex] using he

variable [TopologicalSpace Z] [T1Space Z]

/-- Together with the thick reserved sets, this produces the codes
and all fiber conditions used for the matching. -/
theorem blocks (hs : HS Z) (big : ¬ D.Countable) (hr : Ranks D s)
    (prep : Reservations D s R) (extra : Z ↪ L)
    (thick : ∀ a b, b ≤ s a → ∀ i, ∀ U ∈ 𝓝 a, (U ∩ R b i).Infinite) :
    ∃ q : Z → Code Rk L, Side q ∧ (∀ x, (q x).2 = none ↔ x ∈ D) ∧
      ∀ c, {x | q x = c}.Countable ∧ {x | q x = c}.Infinite := by
  obtain ⟨c,flag,keep,ct⟩ := complete prep extra
  have size := hr.level_countable hs.spread
  have ext : ∀ a b, b ≤ s a → ∀ i : L, ∀ U ∈ 𝓝 a,
       {x | x ∈ U ∧ s x = b ∧ c x = some i}.Infinite := by
    intro a b le i U hu
    apply (thick a b le i U hu).mono
    exact fun x hx => ⟨hx.1,(prep.tier b i _ hx.2).1,keep b i x hx.2⟩
  refine ⟨fun x => (s x,c x),hr.side c flag ext,flag,?_⟩
  rintro ⟨b,_|i⟩
  · have eq : {x | (s x,c x) = (b,none)} = level D s b := by
      ext x
      simp [flag,level,and_comm]
    rw [eq]
    exact ⟨size b,hr.all_levels big size b⟩
  · obtain ⟨a,_,lt⟩ := unbounded big size b
    have eq : {x | (s x,c x) = (b,some i)} = {x | s x = b ∧ c x = some i} := by
      ext x
      simp
    rw [eq]
    exact ⟨ct b i,(ext a b lt.le i univ univ_mem).mono (fun _ h => h.2)⟩

end TorontoBlocks
