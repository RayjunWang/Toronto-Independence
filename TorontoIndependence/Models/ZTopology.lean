import TorontoIndependence.Models.ZChoice
import TorontoIndependence.Models.ZTarget

/-!
# Producing the topology as a set in the quotient
-/
namespace BV
open Sets
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]
namespace Name

def basicOpen (d t : Name B) := ball t fun x => bex d fun e => mem x e ⊓ linked e t

theorem basic_cong (d : Name B) : Cong (basicOpen d) :=
  Cong.ball .id fun x => Cong.bex (.const d) fun e =>
    (Cong.const (mem x e)).inf (Cong.linked (.const e) .id)

end Name
open Name
namespace Ultra
variable (U : Ultra B)

theorem basic_iff (d t : Name B) : U.yes (basicOpen d t) ↔ BasicOpen (U.read d) (U.read t) := by
  have p : Cong (fun x => bex d fun e => mem x e ⊓ linked e t) :=
    Cong.bex (.const d) fun e => (Cong.mem .id (.const e)).inf (.const _)
  rw [basicOpen,U.ball_iff p,BasicOpen,U.all_read]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  have q : Cong (fun e => mem x e ⊓ linked e t) :=
    (Cong.mem (.const x) .id).inf (Cong.linked .id (.const t))
  rw [U.bex_iff q,U.ex_read]
  apply exists_congr
  intro e
  rw [U.inf,U.linked_iff]
  rfl

theorem exists_generated (X D : U.World) : ∃ T, Generates X D T := by
  obtain ⟨d,rfl⟩ := U.rep D
  obtain ⟨P,p⟩ := U.power_exists X
  obtain ⟨T,t⟩ := U.separate (P := BasicOpen (U.read d))
    (f := basicOpen d) ⟨basic_cong d,U.basic_iff d⟩ P
  exact ⟨T,fun u => (t u).trans (and_congr_left' (p u))⟩

theorem inter_exists (x y : U.World) :
    ∃ t : U.World, ∀ z, z ∈ t ↔ z ∈ x ∧ z ∈ y := by
  obtain ⟨b,rfl⟩ := U.rep y
  exact U.separate (P := fun z => z ∈ U.read b)
    (f := fun z => mem z b) ⟨Cong.mem .id (.const b),fun _ => Iff.rfl⟩ x

theorem topology {X D T : U.World} (b : Basis X D) (h : Generates X D T) :
    Sets.Topology X T := by
  have sub : ∀ u, u ∈ T → IsSub u X := fun u t => ((h u).mp t).1
  refine ⟨sub,?_,?_,?_,?_⟩
  · obtain ⟨e,p⟩ := U.zfc.empty
    exact ⟨e,(h e).mpr ⟨fun x m => False.elim (p x m),fun x m => False.elim (p x m)⟩,p⟩
  · apply (h X).mpr
    refine ⟨fun _ m => m,?_⟩
    intro x m
    obtain ⟨d,t,u⟩ := b.cover x m
    exact ⟨_,t,u,b.subsets d t⟩
  · intro u v tu tv
    obtain ⟨w,k⟩ := U.inter_exists u v
    refine ⟨w,(h w).mpr ⟨fun x m => sub _ tu _ ((k x).mp m).1,?_⟩,k⟩
    intro x m
    obtain ⟨mu,mv⟩ := (k x).mp m
    obtain ⟨d,hd,dx,ds⟩ := ((h u).mp tu).2 x mu
    obtain ⟨e,he,ex,es⟩ := ((h v).mp tv).2 x mv
    obtain ⟨c,hc,cx,cd,ce⟩ := b.refine d e x hd he dx ex
    exact ⟨c,hc,cx,fun y t => (k y).mpr ⟨ds _ (cd y t),es _ (ce y t)⟩⟩
  · intro A S
    obtain ⟨w,k⟩ := U.union_exists A
    refine ⟨w,(h w).mpr ⟨?_,?_⟩,k⟩
    · intro x m
      obtain ⟨u,t,a⟩ := (k x).mp m
      exact sub u (S u t) x a
    · intro x m
      obtain ⟨u,t,a⟩ := (k x).mp m
      obtain ⟨d,hd,dx,ds⟩ := ((h u).mp (S u t)).2 x a
      exact ⟨d,hd,dx,fun y c => (k y).mpr ⟨u,t,ds y c⟩⟩

end Ultra
end
end BV
