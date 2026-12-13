import PolygonDissection.Research.RowGraph.TreeCaps
import PolygonDissection.Research.RowGraph.TotalEstimate
import PolygonDissection.Research.RowGraph.WholeRow

/-! # A reversal on every unmarked pair induces an involution on the sides -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

theorem gap_block {α : ℝ} (o : W.Ordered α) {B}
    (n : (W.part B).tally WalkData.marks = 0)
    {i} (e : W.block i = B) :
    W.next i = i ∧ ∀ b, W.join (i,b) = (i,b) := by
  have all (j) (h : W.block j = W.block i) : ¬W.mark j := by
    have z := (W.part B).total_marks
    change (W.part B).tally WalkData.marks = _ at z
    have m := sum_eq_zero_iff.mp (z.symm.trans n) ⟨j,h.trans e⟩ (mem_univ _)
    intro t
    have hit := ((W.embedding B).mark ⟨j,h.trans e⟩).mp t
    simp only [if_pos hit] at m
    contradiction
  obtain ⟨g,k,_⟩ := W.unmarked o all
  refine ⟨k,fun b => (W.join_eq _).mpr ?_⟩
  cases b
  · simpa only [Track.node,Bool.false_eq_true,if_false,W.next.symm_apply_eq.mpr k.symm] using g
  exact g

end Wiring

end
end PolygonDissection.Research.RowGraph

namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))

local notation "R" => Side D.s
local notation "J" => nearEnd D.s D.hs

variable {α : ℝ} (o : (D.wiring p).Ordered α)
include o

theorem right_single {s} (q : ((N).part (D.rightBlock p s)).tally WalkData.marks = 0) :
    (D.rightPort s false).1 = (D.rightPort s true).1 := by
  have e := ((N).gap_block o q (D.port_block p s true)).1
  rw [D.wire_track] at e
  exact e

variable (bounds : ∀ j, ((D.wiring p).part j).Bounds)
    (no : ∀ s t, (D.wiring p).move (D.rightPort s false) ≠ D.rightPort t false)
include bounds no

theorem reverse_port {s} (q : ((N).part (D.rightBlock p s)).tally WalkData.marks = 0) :
    ∃ t, D.rightBlock p t = D.rightBlock p s ∧ t ≠ s ∧
      (N).move (D.rightPort s false) = D.rightPort t true ∧
      (N).move (D.rightPort t false) = D.rightPort s true := by
  let i := (D.rightPort s false).1
  let d := (N).move (D.rightPort s false)
  have key : (N).block d.1 = D.rightBlock p s :=
    ((N).block_move _).trans (D.port_block p s false)
  have fixed : (N).join d = d := ((N).gap_block o q key).2 d.2
  have right : (N).kind d.1 = true := by
    cases e : (N).kind d.1
    · have l := (bounds _).mixing ⟨((N).meets_iff _ false).mpr ⟨d,key,fixed,e⟩,D.block_meets p s⟩
      omega
    rfl
  obtain ⟨t,et⟩ := D.port_rep p fixed right
  have bit : d.2 = true := by
    cases b : d.2
    · rw [b] at et
      exact (no s t et.symm).elim
    rfl
  rw [bit] at et
  have m := (D.port_block p t true).symm.trans ((congrArg (fun z => (N).block z.1) et).trans key)
  have n : t ≠ s := by
    rintro rfl
    exact (N).swap_ne i ((congrArg Prod.fst et.symm).trans (D.right_single p o q).symm)
  refine ⟨t,m,n,et.symm,?_⟩
  have flip : (N).flip i = true := by
    change xor false ((N).flip i) = true at bit
    simpa using bit
  have sw : (N).swap i = (D.rightPort t false).1 :=
    (congrArg Prod.fst et.symm).trans (D.right_single p o (s := t) (by rw [m];exact q)).symm
  change ((N).swap (D.rightPort t false).1,xor false ((N).flip (D.rightPort t false).1)) =
    ((D.rightPort s true).1,true)
  rw [← sw,(N).swap_inv i,(N).flip_swap,flip,← D.right_single p o q]
  rfl

/-- On the two exceptional rows the side permutation is fixed.
All other values come with actual paths and an actual inverse. -/
theorem side_pairing {x y : R}
    (sing : ∀ s, s = x ∨ s = y → ((N).part (D.rightBlock p s)).sides true = 1)
    (q : ∀ s, s ≠ x → s ≠ y → ((N).part (D.rightBlock p s)).tally WalkData.marks = 0) :
    ∃ P : Equiv.Perm R, Function.Involutive P ∧ (∀ s, P s = s ↔ s = x ∨ s = y) ∧
      ∀ s, s ≠ x → s ≠ y → (N).move (D.rightPort s false) = D.rightPort (P s) true := by
  have e (s) : ∃ t, (s = x ∨ s = y → t = s) ∧
      (s ≠ x → s ≠ y → D.rightBlock p t = D.rightBlock p s ∧ t ≠ s ∧
        (N).move (D.rightPort s false) = D.rightPort t true ∧
        (N).move (D.rightPort t false) = D.rightPort s true) := by
    by_cases b : s = x ∨ s = y
    · exact ⟨s,fun _ => rfl,fun l r => (b.elim l r).elim⟩
    push_neg at b
    obtain ⟨t,z⟩ := D.reverse_port p o bounds no (q s b.1 b.2)
    exact ⟨t,fun h => (h.elim b.1 b.2).elim,fun _ _ => z⟩
  choose f' fixed matched using e
  have inj (s t) (eq : D.rightPort s true = D.rightPort t true) : s = t :=
    D.end₂_inj (congrArg D.site eq)
  have inv : Function.Involutive f' := by
    intro s
    by_cases b : s = x ∨ s = y
    · rw [fixed s b,fixed s b]
    push_neg at b
    have a := matched s b.1 b.2
    by_cases u : f' s = x ∨ f' s = y
    · exact (a.2.1 ((D.one_right p (sing _ u)).unique
        (show D.rightBlock p (f' s) = D.rightBlock p (f' s) from rfl) a.1.symm)).elim
    push_neg at u
    exact inj _ _ ((matched _ u.1 u.2).2.2.1.symm.trans a.2.2.2)
  refine ⟨⟨f',f',inv,inv⟩,inv,fun s => ⟨?_,fixed s⟩,fun s l r => (matched s l r).2.2.1⟩
  intro z
  by_contra! h
  exact (matched s h.1 h.2).2.1 z

end
end PolygonDissection.Research.RowGraph.Diagram
