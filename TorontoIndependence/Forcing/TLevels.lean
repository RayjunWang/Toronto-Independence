import TorontoIndependence.Forcing.TRanks

/-!
# Countable levels and countable representatives of the ambient fibers

All the sets of representatives here are actual sets of the ground
model. A given representative need not have the indicated rank at every
condition. The selection of a nearby one also decides its rank.
-/
open Set Function TorontoRanks TT.Q TT.Pt
namespace TT
variable {I : Type 1} {S : Set I} {D : Set (Layer I)} {T : Scene I}
variable {p q : Q I} {x : Pt I} {F : Set (Test I)}
variable {Y : Subname I} {r : Level I}

def Possible (Y : Subname I) (r : Level I) (b : Rk) : Set Rk :=
  {a | ∃ p, Holds p (Y a) true ∧ Holds p (r (root a)) b}

theorem Ranked.countable (hr : Ranked S D T Y r) (h : Space S D T) (b : Rk) :
    (Possible Y r b).Countable := by
  classical
  by_contra bad
  obtain ⟨a,inj,mem⟩ := embed bad
  choose p hp hv using (show ∀ i, ∃ q, Holds q (Y (a i)) true ∧ Holds q (r (root (a i))) b from mem)
  choose q pq _ F inc fin up using (fun i => hr.upper (root (a i)) (on_root _ _) (p i))
  obtain ⟨i,j,lt,v,iv,jv,hit⟩ :=
    h.hs Unit q (fun i _ => root (a i)) F fin inc
  have diff : root (I := I) (a i) ≠ root (a j) :=
    fun eq => lt.ne (inj (root_inj eq))
  have l := up j _ diff _ jv ((hp i).mono ((pq i).trans iv))
    ((hv i).mono ((pq i).trans iv)).fixed (fun u vu => hit u vu ())
  rw [hv i v ((pq i).trans iv),hv j _ (pq j)] at l
  exact lt_irrefl b l

theorem Ranked.many (hr : Ranked S D T Y r) (h : Space S D T) (hy : Large D Y)
    (p : Q I) (b : Rk) {L : Set (Pt I)} (fl : L.Finite) :
    ∃ a, root a ∉ L ∧ ∃ q ≥ p, Holds q (Y a) true ∧ Holds q (r (root a)) b := by
  have ct : (Iic b).Countable := by
    apply ((Set.countable_coe_iff.mp (TorontoHS.small b)).insert b).mono
    exact fun _ ha => (show _ ≤ b from ha).eq_or_lt
  obtain ⟨c,hi⟩ := bound (ct.biUnion fun k _ => hr.countable h k) id
  obtain ⟨u,pu,a,ca,yes⟩ := hy.more p c
  obtain ⟨v,uv,fix⟩ := (hr.reads (root a)).stable u
  have lt : b < r (root a) v := by
    by_contra! small
    exact ca.not_ge (hi a (mem_iUnion₂.mpr ⟨_,small,v,yes.mono uv,fix⟩)).le
  obtain ⟨z,hz,w,vw,yz,fz,_⟩ :=
    hr.lower _ (on_root _ _) _ fix _ lt ∅ (empty_subset _) finite_empty L fl
  exact ⟨z,hz,w,pu.trans (uv.trans vw),yz,fz⟩

def Representatives (S : Set I) (T : Scene I) (r : Level I)
    (B : Rk → Set (Pt I)) :=
  ∀ b, (B b).Countable ∧ (∀ y ∈ B b, On S y) ∧
    ∀ x, On S x → ∀ p, FixedAt p (r x) → b ≤ r x p →
      ∀ F ⊆ T.tests, F.Finite → ∃ y ∈ B b, ∃ q ≥ p, Holds q (r y) b ∧
        Above q (fun v => Cell F v y x)

theorem Ranked.reps (hr : Ranked S D T Y r) (h : Space S D T) :
    ∃ B, Representatives S T r B := by
  classical
  let R := fun b => {z : Q I × Pt I | On S z.2 ∧ Holds z.1 (r z.2) b}
  choose C inc ct hit using (fun b => (h.hs Unit).dense Prod.fst (fun z _ => z.2) (R b))
  refine ⟨fun b => Prod.snd '' C b,?_⟩
  intro b
  refine ⟨(ct b).image _,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (inc b hv).1
  intro x hx p fx le F sub fin
  have ex : ∃ y, On S y ∧ ∃ u ≥ p, Holds u (r y) b ∧ Above u (fun v => Cell F v y x) := by
    rcases le.eq_or_lt with eq|lt
    · exact ⟨x,hx,_,le_rfl,eq.symm ▸ fx,fun _ _ => .refl _ _ _⟩
    obtain ⟨a,_,u,pu,_,fr,hy⟩ := hr.lower _ hx _ fx _ lt F sub fin ∅ finite_empty
    exact ⟨_,on_root a _,u,pu,fr,hy⟩
  obtain ⟨y,hy,u,pu,fr,agree⟩ := ex
  obtain ⟨z,hz,q,uq,zq,close⟩ := hit b (u,y) ⟨hy,fr⟩ u le_rfl _ sub fin
  exact ⟨z.2,mem_image_of_mem _ hz,q,pu.trans uq,(inc b hz).2.mono zq,
    fun v qv => (close v qv ()).trans (agree v (uq.trans qv))⟩

/-- The upper witness also bounds all nearby ambient points weakly.
The rank is strict on other genuine members of the subspace. -/
theorem Ranked.weak (hr : Ranked S D T Y r) (inc : F ⊆ T.tests) (fin : F.Finite)
    (up : Upper Y r x F p) {y : Pt I} (hy : On S y) (pq : p ≤ q)
    (fy : FixedAt q (r y)) (hit : Above q (fun v => Cell F v y x)) :
    r y q ≤ r x p := by
  by_contra! lt
  obtain ⟨a,ne,v,qv,yes,fa,agree⟩ :=
    hr.lower _ hy _ fy _ lt _ inc fin {x} (finite_singleton _)
  have e := up _ ne _ (pq.trans qv) yes fa.fixed
    (fun w vw => (agree _ vw).trans (hit _ (qv.trans vw)))
  exact e.ne fa.now

end TT
