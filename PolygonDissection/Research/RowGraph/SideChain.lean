import PolygonDissection.Research.RowGraph.SingleOwner

/-! # The chain of real edges on a host side

The side itself is the unique downward step. All other steps lie
between its endpoints, carry actual owners and are traversed in the
opposite direction. Consecutive real steps meet at a unique mark.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable (h : RayUnique w)
local notation "σ" => follow w h
open Equiv.Perm

include B

theorem rising (A : Charts w h) {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    Up (σ) A.pos j ↔ j ≠ s.val := by
  rw [B.rim_bank w h A ((B.rim_same w h same).mp (B.exterior_rim w s.property))]
  exact not_congr ⟨fun e => (B.exterior_unique w h same s.property e).symm,
    fun e => by rw [e]; exact s.property⟩

theorem limits (A : Charts w h) {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    A.pos (σ s.val) ≤ A.pos j ∧ A.pos j ≤ A.pos s.val := by
  have step (x) (sx : (σ).SameCycle s.val x) (ne : x ≠ s.val) :
      A.pos x < A.pos (σ x) := (B.rising w h A (s := s) sx).mpr ne
  constructor
  · have next : (σ).SameCycle (σ s.val) j := sameCycle_apply_left.mpr same
    apply along_cycle next (P := fun x => A.pos (σ s.val) ≤ A.pos x) le_rfl
    intro x sx a
    by_cases eq : x = s.val
    · rw [eq]
    exact a.trans (step x (sameCycle_apply_left.mp sx) eq).le
  by_contra! high
  obtain ⟨x,jx,high',lo⟩ := cycle_exit same.symm (fun x => A.pos s.val < A.pos x) high
    (lt_irrefl _)
  exact lo (high'.trans (step _ (same.trans jx) (fun e => high'.ne (congrArg A.pos e.symm))))

theorem step_segment {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    w.edges.p j ∈ segment ℝ (w.edges.q s.val) (w.edges.p s.val) := by
  obtain ⟨A⟩ := charts_exist w h
  obtain ⟨lo,hi⟩ := B.limits w h A (s := s) same
  let L := A.line s.val
  have p : L.On (w.edges.p j) := by
    rw [show L = A.line j from A.same _ _ same]
    exact (A.along j).1
  have u := (A.along s.val).2
  have v := (A.along s.val).1
  rw [A.finish,Charts.pos,A.same _ _ same.symm] at lo
  rw [Charts.pos,Charts.pos,A.same _ _ same.symm] at hi
  exact L.on_segment u v p lo hi

theorem real_mark {s : Side w} {j : X} (same : (σ).SameCycle s.val j)
    (ne : j ≠ s.val) (next : σ j ≠ s.val) : Mark w (w.edges.q j) := by
  have b := ((B.rim_same w h same).mp (B.exterior_rim w s.property))
  have no : ¬ Fold w h j := by
    rw [B.rim_fold w h b]
    rintro (own|own)
    · exact ne (B.exterior_unique w h same s.property own).symm
    exact next (B.exterior_unique w h (sameCycle_apply_right.mpr same) s.property own).symm
  obtain ⟨x,rfl,_⟩ := B.mark_real w h no
  exact B.through_mark w h no

theorem chain_real {s : Side w} {j : X} (same : (σ).SameCycle s.val j)
    (ne : j ≠ s.val) : w.edges.owner j ≠ none :=
  fun e => ne (B.exterior_unique w h same s.property e).symm

omit B in
theorem actual_step {j : X} {i : K} (e : w.edges.owner j = some i) :
    trueEdge (P i) (w.edges.p j) (w.edges.q j) := by
  have eq := w.edges.edge j
  rw [e] at eq
  exact eq

theorem step_inside {j : X} {i : K} (e : w.edges.owner j = some i) :
    segment ℝ (w.edges.p j) (w.edges.q j) ⊆ P i := by
  intro p hp
  have f := (actual_step w e).2.2.2.1 hp
  exact (B.pieces i).1.isClosed.frontier_subset f

theorem real_mark_injective {i j : X} (fi : ¬ Fold w h i) (fj : ¬ Fold w h j)
    (eq : w.edges.q i = w.edges.q j) : i = j := by
  obtain ⟨x,rfl,_⟩ := B.mark_real w h fi
  obtain ⟨y,rfl,_⟩ := B.mark_real w h fj
  exact congrArg Subtype.val ((B.mark_through w h
    (B.through_mark w h (x := y) fj)).unique ⟨fi,eq⟩ ⟨fj,rfl⟩)

open CellKernelCount LeafRealAngleFiber

theorem mark_three {p : Plane} (he : Mark w p) : 3 ≤ degree D p := by
  have local' := B.local_count w (active_vertex w he.1)
  have nc : ¬trueCorner H p := fun f => he.2.1 ((B.mem_corners w).mpr f)
  rw [if_pos he.1,if_neg nc,if_pos he] at local'
  have two : 2 ≤ (trueSectors D p).card := by
    have pos := Finset.card_pos.mpr he.1
    by_contra! bad
    obtain ⟨d,eq⟩ := Finset.card_eq_one.mp (show (trueSectors D p).card = 1 by omega)
    have ang := he.2.2
    rw [mass,eq,Finset.sum_singleton,div_eq_iff Real.pi_ne_zero,one_mul] at ang
    have mem : d ∈ trueSectors D p := eq.symm ▸ Finset.mem_singleton_self d
    exact (flat w d).mpr ang ((sector_mem w d).mp mem).2
  omega

/-- Each mark uses a distinct unit of the actual Euler surplus. -/
theorem mark_bound (count : Surplus w) : (marks w).card + 2 ≤ 2 * Fintype.card K := by
  have bound : (marks w).card ≤ ∑ p ∈ w.vertices, (degree D p - 2) := by
    rw [marks,Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro p _
    split
    · have := B.mark_three w ‹_›
      omega
    exact Nat.zero_le _
  rw [Finset.sum_subtype w.vertices (fun _ => Iff.rfl)] at bound
  exact (Nat.add_le_add_right bound _).trans_eq count

end Tiling

end
end PolygonDissection.Research.RowGraph
