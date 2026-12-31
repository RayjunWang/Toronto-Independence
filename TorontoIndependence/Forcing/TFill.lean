import TorontoIndependence.Forcing.TPaint

/-!
# Copying a finite color pattern

The new layer of a common extension may contain extraneous assignments.
Keep all other layers, and replace just that layer by the required
assignments extending the prescribed table A.
-/

open Set Function TorontoRanks TT.Q TT.Pt
open TorontoCopy (Bits Good)

namespace TT

variable {I : Type 1} {J : Type}
variable {S : Set I} {D : Set (Layer I)} {T : Scene I} {i : I}
variable {p q : Q I} {K : Set (Move I)} {B : Set (Test I)} {N : Set ℕ}

theorem res_excl {l : Layer I} (out : l ∉ D) : D ⊆ ({l} : Set (Layer I))ᶜ :=
  fun _ h e => out (mem_singleton_iff.mp e ▸ h)

theorem Q.absorb (pq : p ≤ q) {r : Q I} (keep : res {dye i}ᶜ q ≤ r)
    (ink : colors i p ⊆ colors i r) : p ≤ r :=
  res_split (colors_le ink) ((res_mono _ pq).trans keep)

theorem Q.replace (i : I) {A : Bits (Pt I)} (ok : Good A) (p : Q I) :
    ∃ q, res {dye i}ᶜ p ≤ q ∧ colors i q = A := by
  obtain ⟨v,ov,eq⟩ := as_colors i ok
  obtain ⟨q,e,k⟩ := paste {dye i} v p
  rw [ov.eq] at e
  have g : colors i (res {dye i} q) = colors i q := by
    ext a
    exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩
  exact ⟨q,by rw [← k]; exact res_le _ _,by rw [← g,e,eq]⟩

namespace Paint

def Prepared (i : I) (K : Set (Move I)) (N : Set ℕ) (z : Tuple I J) (p : Q I) :=
  ∀ s ≥ p, ∀ j, ∀ m ∈ K, ∀ n ∈ N, ∃ b, (m s (z j),n,b) ∈ colors i p

theorem prepare [Finite J] (h : Space S D T) (i : I) (ik : K ⊆ T.moves) (fk : K.Finite)
    (fn : N.Finite) (z : Tuple I J) (p : Q I) : ∃ q ≥ p, Prepared i K N z q := by
  obtain ⟨u,pu,fix⟩ := fixMoves h ik fk (finite_range z) p
  let P := fun a : (Move I × J) × ℕ => fun q : Q I =>
    ∃ b, BitAt (colorKey i (a.1.1 u (z a.1.2)) a.2) q b
  have step : ∀ a, ∀ v, ∃ q ≥ v, P a q := by
    intro a v
    obtain ⟨q,vq,t⟩ := bit_unassigned v (colorKey i (a.1.1 u (z a.1.2)) a.2)
    exact ⟨q,vq,_,t⟩
  have mono : ∀ a, ∀ v q, v ≤ q → P a v → P a q := by
    rintro a v q vq ⟨b,t⟩
    exact ⟨b,t.mono vq⟩
  obtain ⟨q,uq,ok⟩ := finite_step (P := P) ((fk.prod finite_univ).prod fn)
    (fun a _ => step a) (fun a _ => mono a) u
  refine ⟨q,pu.trans uq,?_⟩
  intro s qs j m hm n hn
  have e : m s (z j) = m u (z j) := fix m hm _ (mem_range_self j) _ (uq.trans qs)
  rw [e]
  exact ok ((m,j),n) ⟨⟨hm,mem_univ _⟩,hn⟩

def Pattern (K : Set (Move I)) (N : Set ℕ) (A : Bits (Pt I)) (d z : Tuple I J)
    (p : Q I) :=
  (∀ j k, ∀ m ∈ K, ∀ g ∈ K, m p (d j) = g p (d k) → m p (z j) = g p (z k)) ∧
  (∀ j, ∀ m ∈ K, ∀ n ∈ N, ∃ b, (m p (z j),n,b) ∈ A) ∧
  (∀ j, ∀ m ∈ K, ∀ n ∈ N, ∀ b, (m p (d j),n,b) ∈ A → (m p (z j),n,b) ∈ A)

theorem fill [Finite J] (h : Space S D T) (off : dye i ∉ D)
    (ik : K ⊆ T.moves) (fk : K.Finite) (fn : N.Finite)
    {A : Bits (Pt I)} (ok : Good A) {d z : Tuple I J}
    (hd : ∀ j, On (insert i S) (d j)) (hz : ∀ j, On (insert i S) (z j))
    (pat : Above p (Pattern K N A d z)) :
    ∃ q, res {dye i}ᶜ p ≤ q ∧ A ⊆ colors i q ∧
      ∀ s ≥ q, ∀ j, ∀ m ∈ K, ∀ n ∈ N, color S i m n s (d j) = color S i m n s (z j) := by
  obtain ⟨u,pu,fix⟩ := fixMoves h ik fk ((finite_range d).union (finite_range z)) p
  obtain ⟨unq,prepared,fits⟩ := pat u pu
  let g := fun a : Move I × J => (a.1 u (d a.2),a.1 u (z a.2))
  let R := g '' (K ×ˢ univ)
  have fr : R.Finite := (fk.prod finite_univ).image _
  obtain ⟨B,ext⟩ := TorontoCopy.full ok
  have one : ∀ {x y z}, (x,y) ∈ R → (x,z) ∈ R → y = z := by
    rintro x y w ⟨⟨m,j⟩,⟨hm,_⟩,e⟩ ⟨⟨l,k⟩,⟨hl,_⟩,f⟩
    obtain ⟨a,rfl⟩ := Prod.mk.inj e
    obtain ⟨b,rfl⟩ := Prod.mk.inj f
    exact unq j k _ hm _ hl (a.trans b.symm)
  have oldbits : ∀ {x y}, (x,y) ∈ R → ∀ n ∈ N, ∀ b, (x,n,b) ∈ A → B y n = b := by
    rintro x y ⟨⟨m,j⟩,⟨hm,_⟩,e⟩ n hn b mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ext _ _ _ (fits j m hm n hn b mem)
  obtain ⟨C,valid,ac,agree⟩ := TorontoCopy.put ok fr fn B one oldbits
  obtain ⟨q,uq,eq⟩ := Q.replace i valid u
  have inc : A ⊆ colors i q := ac.trans eq.ge
  refine ⟨q,(res_mono _ pu).trans uq,inc,?_⟩
  intro s qs j m hm n hn
  have onN := ((h.act (ik hm)).acts s).mono (subset_insert i S)
  have acts : ∀ x ∈ range d ∪ range z, m s x = m u x := fun x hx =>
    ((h.act (ik hm)).moves x).uses.restrict (f := fun w => m w x) (fix m hm x hx) s
      ((res_subset (res_excl off) u).trans (uq.trans qs))
  change table i s (cut (insert i S) (m s (d j))) n =
    table i s (cut (insert i S) (m s (z j))) n
  rw [cut_eq (onN.preserves (hd j)),cut_eq (onN.preserves (hz j)),
    acts _ (Or.inl (mem_range_self j)),acts _ (Or.inr (mem_range_self j))]
  obtain ⟨b,memb⟩ := prepared j m hm n hn
  have hit : (m u (d j),m u (z j)) ∈ R :=
    mem_image_of_mem g (show (m,j) ∈ K ×ˢ univ from ⟨hm,mem_univ j⟩)
  have mc := agree _ _ hit n hn
  rw [ext _ _ _ memb] at mc
  exact (table_ok i s _ _ _ (colors_mono _ qs (eq.ge mc))).trans
    (table_ok i s _ _ _ (colors_mono _ qs (inc memb))).symm

end Paint
end TT
