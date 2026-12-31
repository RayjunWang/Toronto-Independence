import TorontoIndependence.Forcing.TAction

/-!
# Finite collections of words

Concatenation appends the next letter to the right. A word is stored
as its actual action as a function of the current condition.
-/

open Set Function TorontoRanks TT.Q TT.Pt
namespace TT
variable {I : Type 1} {K H : Set (Move I)} {m n : ℕ} {a b : Move I}

def words (K : Set (Move I)) : ℕ → Set (Move I)
  | 0 => {unitMove I}
  | n+1 => words K n ∪ (fun w : Move I × Move I => thenDo w.1 w.2) '' (words K n ×ˢ K)

namespace words

theorem fin (fk : K.Finite) (n : ℕ) : (words K n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih => exact ih.union ((ih.prod fk).image _)

theorem one (K : Set (Move I)) (n : ℕ) : unitMove I ∈ words K n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact Or.inl ih

theorem add (u : a ∈ words K n) (v : b ∈ K) : thenDo a b ∈ words K (n+1) :=
  Or.inr ⟨(a,b),⟨u,v⟩,rfl⟩

theorem single (u : a ∈ K) : a ∈ words K 1 := add (one K 0) u

theorem longer (K : Set (Move I)) (le : n ≤ m) : words K n ⊆ words K m := by
  induction m,le using Nat.le_induction with
  | base => exact Subset.rfl
  | succ _ _ ih => exact fun _ e => Or.inl (ih e)

theorem mono (sub : K ⊆ H) (le : n ≤ m) : words K n ⊆ words H m := by
  apply Subset.trans _ (longer H le)
  clear le
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rintro _ (u|⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩)
    · exact Or.inl (ih u)
    · exact add (ih ha) (sub hb)

theorem compose (ha : a ∈ words K m) (hb : b ∈ words K n) :
    thenDo a b ∈ words K (m+n) := by
  induction n generalizing b with
  | zero =>
    have e : b = unitMove I := hb
    subst b
    exact ha
  | succ n ih =>
    rcases hb with u|⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    · exact Or.inl (ih u)
    · exact add (a := thenDo a s) (b := t) (ih hs) ht

theorem backwards (sub : ∀ k ∈ K, inv k ∈ H) (ha : a ∈ words K n) :
    inv a ∈ words H n := by
  induction n generalizing a with
  | zero =>
    have e : a = unitMove I := ha
    subst a
    exact one H 0
  | succ n ih =>
    rcases ha with u|⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    · exact Or.inl (ih u)
    · rw [Nat.add_comm]
      exact compose (single (sub t ht)) (ih hs)

theorem group (g : GroupLaws H) (sub : K ⊆ H) (n : ℕ) : words K n ⊆ H := by
  induction n with
  | zero => exact singleton_subset_iff.mpr g.one
  | succ n ih =>
    rintro _ (u|⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩)
    · exact ih u
    · exact g.mul (ih hs) (sub ht)

theorem acts {S : Set I} {D : Set (Layer I)} (each : ∀ h ∈ K, Admissible S D h)
    (u : a ∈ words K n) : Admissible S D a := by
  induction n generalizing a with
  | zero =>
    rw [show a = unitMove I from u]
    exact Admissible.id _ _
  | succ _ ih =>
    rcases u with u|⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    · exact ih u
    · exact (ih hs).trans (each t ht)

end words

namespace Pairing

variable (M : Pairing I)

noncomputable def letters (K : Set (Move I)) := K ∪ range M.gen
noncomputable def W (K : Set (Move I)) (n : ℕ) := words (M.letters K) n
noncomputable def group : Set (Move I) :=
  {u | ∃ K ⊆ M.T.moves, K.Finite ∧ ∃ n, u ∈ M.W K n}
noncomputable def next : Scene I :=
  ⟨{t | ∃ g ∈ M.group, ∃ u ∈ M.T.tests, t = pull g u},M.group⟩

theorem Wfin (fk : K.Finite) (n : ℕ) : (M.W K n).Finite :=
  words.fin (fk.union (finite_range _)) n
theorem Wmono (sub : K ⊆ H) (le : n ≤ m) : M.W K n ⊆ M.W H m :=
  words.mono (union_subset_union sub Subset.rfl) le

theorem old_move (e : a ∈ M.T.moves) : a ∈ M.group :=
  ⟨{a},singleton_subset_iff.mpr e,finite_singleton _,1,words.single (Or.inl rfl)⟩

theorem new_move (d : Bool) : M.gen d ∈ M.group :=
  ⟨∅,empty_subset _,finite_empty,1,words.single (Or.inr (mem_range_self _))⟩

theorem laws : GroupLaws M.group := by
  refine ⟨M.old_move M.old.group.one,?_,?_⟩
  · rintro g ⟨K,ik,fk,n,hg⟩
    refine ⟨inv '' K,?_,fk.image _,n,words.backwards (K := M.letters K) ?_ hg⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact M.old.group.rev (ik ha)
    · rintro a (ha|⟨d,rfl⟩)
      · exact Or.inl (mem_image_of_mem _ ha)
      · rw [M.gen_inv]
        exact Or.inr (mem_range_self _)
  · rintro a b ⟨K,ik,fk,n,ha⟩ ⟨H,ih,fh,m,hb⟩
    exact ⟨K ∪ H,union_subset ik ih,fk.union fh,n+m,
      words.compose (M.Wmono subset_union_left le_rfl ha) (M.Wmono subset_union_right le_rfl hb)⟩

theorem previous : Ext M.T M.next :=
  ⟨fun t ht => ⟨_,M.laws.one,t,ht,rfl⟩,fun _ h => M.old_move h⟩

theorem legal (ha : a ∈ M.group) : Admissible M.S M.dom a := by
  obtain ⟨K,ik,_,n,e⟩ := ha
  apply words.acts _ e
  rintro h (hh|⟨d,rfl⟩)
  · exact (M.old.act (ik hh)).mono Subset.rfl (subset_insert _ _)
  · exact M.acts d

theorem actsW (ik : K ⊆ M.T.moves) (fk : K.Finite) (ha : a ∈ M.W K n) :
    Admissible M.S M.dom a := M.legal ⟨_,ik,fk,n,ha⟩

theorem cl {t : Test I} (ht : t ∈ M.next.tests) : Clopen M.S M.dom t := by
  obtain ⟨g,hg,u,hu,rfl⟩ := ht
  exact ((M.old.cl hu).mono Subset.rfl (subset_insert _ _)).comp (M.legal hg)

theorem closed {t : Test I} (hu : a ∈ M.group) (ht : t ∈ M.next.tests) :
    pull a t ∈ M.next.tests := by
  obtain ⟨g,hg,u,e,rfl⟩ := ht
  exact ⟨_,M.laws.mul hu hg,u,e,rfl⟩

theorem limit_words {A : Set (Move I)} (inc : A ⊆ M.group) (fa : A.Finite) :
    ∃ K ⊆ M.T.moves, K.Finite ∧ ∃ n, A ⊆ M.W K n := by
  classical
  induction A,fa using Set.Finite.induction_on with
  | empty => exact ⟨∅,empty_subset _,finite_empty,0,empty_subset _⟩
  | @insert a A _ _ ih =>
    obtain ⟨K,ik,fk,n,sub⟩ := ih (fun _ h => inc (Or.inr h))
    obtain ⟨H,ih,fh,m,u⟩ := inc (mem_insert _ _)
    exact ⟨K ∪ H,union_subset ik ih,fk.union fh,max n m,
      insert_subset (M.Wmono subset_union_right (le_max_right _ _) u)
        (sub.trans (M.Wmono subset_union_left (le_max_left _ _)))⟩

theorem bounds {F : Set (Test I)} (inc : F ⊆ M.next.tests) (ff : F.Finite)
    {A : Set (Move I)} (ia : A ⊆ M.group) (fa : A.Finite) :
    ∃ B ⊆ M.T.tests, B.Finite ∧ ∃ K ⊆ M.T.moves, K.Finite ∧
      ∃ n, A ⊆ M.W K n ∧ ∀ t ∈ F, ∃ w ∈ M.W K n, ∃ b ∈ B, t = pull w b := by
  classical
  have := ff.to_subtype
  choose g hg u hu e using (show ∀ t : F, ∃ g ∈ M.group,
    ∃ u ∈ M.T.tests, t.val = pull g u from fun t => inc t.2)
  obtain ⟨K,ik,fk,n,sub⟩ := M.limit_words (union_subset ia (range_subset_iff.mpr hg))
    (fa.union (finite_range _))
  refine ⟨range u,range_subset_iff.mpr hu,finite_range _,K,ik,fk,n,
    subset_union_left.trans sub,?_⟩
  intro t ht
  exact ⟨_,sub (Or.inr (mem_range_self ⟨t,ht⟩)),_,mem_range_self ⟨t,ht⟩,e ⟨t,ht⟩⟩

end Pairing
end TT
