import PolygonDissection.Research.RowGraph.NumberedSides

/-! # Complete sides, cuts and arms at the physical boundary -/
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

omit [Fintype K] in
theorem two_segments {x z y p : Plane} (cut : z ∈ segment ℝ x y) (hp : p ∈ segment ℝ x y) :
    p ∈ segment ℝ x z ∨ p ∈ segment ℝ z y := by
  by_cases b : x = p
  · subst p; exact .inl (left_mem_segment ..)
  by_cases d : y = p
  · subst p; exact .inr (right_mem_segment ..)
  rw [segment_eq_image_lineMap] at cut
  rcases openSegment_subset_union x y (Set.image_subset_range _ _ cut)
      (mem_openSegment_of_ne_left_right b d hp) with rfl|t|t
  · exact .inl (right_mem_segment ..)
  · exact .inl (openSegment_subset_segment _ _ _ t)
  exact .inr (openSegment_subset_segment _ _ _ t)

include B

include w in
theorem no_intrusion {x y p : Plane} {i j : K} (ne : i ≠ j)
    (real : trueEdge (P i) x y) (path : segment ℝ x y ⊆ frontier H)
    (hp : p ∈ segment ℝ x y) (other : p ∈ P j) : p = x ∨ p = y := by
  have m := (B.pieces i).1.isClosed.frontier_subset (real.2.2.2.1 hp)
  have joint : Joint H P p := ⟨path hp,i,j,ne,m,other⟩
  exact real.2.2.2.2 p hp (B.joint_true w joint i m)

include w in
theorem full_owner {x y : Plane} {i j : K} (real : trueEdge (P i) x y)
    (path : segment ℝ x y ⊆ frontier H) (other : segment ℝ x y ⊆ P j) : i = j := by
  obtain ⟨p,hp,ne⟩ := LeafOverlapGeometry.segment_avoids_finite {x,y} x y real.1
  by_contra t
  exact ne (by simpa using B.no_intrusion w t real path hp (other hp))

theorem step_covered {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    segment ℝ (w.edges.p j) (w.edges.q j) ⊆ segment ℝ (w.edges.q s.val) (w.edges.p s.val) := by
  apply (convex_segment ..).segment_subset (B.step_segment w h (s := s) same)
  rw [← follow_point w h j]
  exact B.step_segment w h (s := s) (sameCycle_apply_right.mpr same)

theorem owns_chain {s : Side w} {i : K}
    (full : segment ℝ (w.edges.q s.val) (w.edges.p s.val) ⊆ P i)
    {j : X} (same : (σ).SameCycle s.val j) (ne : j ≠ s.val) : w.edges.owner j = some i := by
  obtain ⟨k,e⟩ := Option.ne_none_iff_exists'.mp (B.chain_real w h (s := s) same ne)
  have rim := (B.rim_same w h same).mp (B.exterior_rim w s.property)
  have eq := B.full_owner w (actual_step w e) rim ((B.step_covered w h (s := s) same).trans full)
  exact eq ▸ e

theorem split_of_complete {s : Side w} {i : K}
    (full : segment ℝ (w.edges.q s.val) (w.edges.p s.val) ⊆ P i) : s ∉ splitSides w h := by
  intro a
  have u := B.owns_chain w h (s := s) full (sameCycle_apply_right.mpr .rfl) (lead_ne w h s)
  have v := B.owns_chain w h (s := s) full
    (sameCycle_apply_right.mpr (sameCycle_apply_right.mpr .rfl)) ((mem_split w h).mp a)
  exact follow_owner w h _ (v.trans u.symm)

theorem complete_side {s : Side w} (full : s ∉ splitSides w h) :
    ∃ i, w.edges.owner (σ s.val) = some i ∧ trueEdge (P i) (w.edges.q s.val) (w.edges.p s.val) ∧
      segment ℝ (w.edges.q s.val) (w.edges.p s.val) ⊆ P i := by
  obtain ⟨i,t⟩ := Option.ne_none_iff_exists'.mp
    (B.chain_real w h (s := s) (sameCycle_apply_right.mpr .rfl) (lead_ne w h s))
  have p := B.step_inside w t
  have e := actual_step w t
  have u := not_not.mp (mt (mem_split w h).mpr full)
  rw [follow_point,← follow_point w h (σ s.val),u] at p e
  exact ⟨i,t,e,p⟩

include h in
theorem complete_true {s : Side w} {i : K}
    (full : segment ℝ (w.edges.q s.val) (w.edges.p s.val) ⊆ P i) :
    trueEdge (P i) (w.edges.q s.val) (w.edges.p s.val) := by
  obtain ⟨k,own,e,_⟩ := B.complete_side w h (s := s) (B.split_of_complete w h (s := s) full)
  have v := B.owns_chain w h (s := s) full (sameCycle_apply_right.mpr .rfl) (lead_ne w h s)
  exact Option.some.inj (own.symm.trans v) ▸ e

theorem full_edge {m : ℕ} {L : ℝ} (a : Regular H m L) {x y : Plane}
    (side : trueEdge H x y) {i : K} (full : segment ℝ x y ⊆ P i) :
    trueEdge (P i) x y := by
  obtain ⟨w⟩ := B.raw
  obtain ⟨s,t|t⟩ := B.realizes_side w a side
  · rw [← t.1,← t.2] at full ⊢
    exact B.complete_true w (B.rays w) (s := s) full
  rw [← t.1,← t.2] at full ⊢
  rw [segment_symm] at full
  exact RegularHull.reverse (B.complete_true w (B.rays w) (s := s) full)

variable {L : ℝ} (a : Regular H 3 L) (three : Fintype.card K = 3)
    (thin : BelowAltitude P L) (count : Surplus w)
include a three thin count

theorem split_in_two (s : Side w) :
    ∃ i j z, i ≠ j ∧ z ∈ segment ℝ (w.edges.q s.val) (w.edges.p s.val) ∧
      trueEdge (P i) (w.edges.q s.val) z ∧ trueEdge (P j) z (w.edges.p s.val) := by
  let h := B.rays w
  let n := follow w h
  have r := B.arm_cycle w a three thin h count s
  have f := B.apex_split w a thin h s
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (B.chain_real w h (s := s)
    (sameCycle_apply_right.mpr .rfl) (lead_ne w h s))
  have same : n.SameCycle s.val (n (n s.val)) :=
    sameCycle_apply_right.mpr (sameCycle_apply_right.mpr .rfl)
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp
    (B.chain_real w h (s := s) same ((mem_split w h).mp f))
  have e := actual_step w hi
  have g := actual_step w hj
  have ne : i ≠ j := fun e => follow_owner w h (n s.val) (hj.trans ((congrArg some e.symm).trans hi.symm))
  refine ⟨i,j,w.edges.p (n (n s.val)),ne,B.step_segment w h (s := s) same,?_,?_⟩
  · rw [follow_point w h] at e
    rw [show w.edges.p (n (n s.val)) = _ from follow_point w h _]
    exact e
  rw [← follow_point w h (n (n s.val))] at g
  unfold n at g
  rw [r] at g
  exact g

theorem arms {x y} (side : trueEdge H x y) :
    ∃ i j z, i ≠ j ∧ z ∈ segment ℝ x y ∧ trueEdge (P i) x z ∧ trueEdge (P j) z y := by
  obtain ⟨s,t|t⟩ := B.realizes_side w a side
  · rw [← t.1,← t.2]
    exact B.split_in_two w a three thin count s
  obtain ⟨i,j,z,nz,hp,hi,hj⟩ := B.split_in_two w a three thin count s
  rw [← t.1,← t.2,segment_symm]
  exact ⟨j,i,z,nz.symm,hp,RegularHull.reverse hj,RegularHull.reverse hi⟩

theorem arm_contains {x y z : Plane} (side : trueEdge H x y) {i : K}
    (hx : x ∈ P i) (hz : z ∈ segment ℝ x y) (mem : z ∈ P i) :
    ∃ t ∈ segment ℝ x y, trueEdge (P i) x t ∧ z ∈ segment ℝ x t := by
  obtain ⟨j,k,t,ne,ht,e,g⟩ := B.arms w a three thin count side
  have p := (B.pieces j).1.isClosed.frontier_subset (e.2.2.2.1 (left_mem_segment ..))
  have q := (B.pieces k).1.isClosed.frontier_subset (g.2.2.2.1 (right_mem_segment ..))
  obtain rfl := B.unsplit w a three thin side.2.1 hx p
  refine ⟨t,ht,e,?_⟩
  rcases two_segments ht hz with h|h
  · exact h
  have path := ((convex_segment ..).segment_subset ht (right_mem_segment ..)).trans side.2.2.2.1
  rcases B.no_intrusion w ne.symm g path h mem with rfl|rfl
  · exact right_mem_segment ..
  exact (ne (B.unsplit w a three thin side.2.2.1 mem q)).elim

theorem arm_true {x y z : Plane} (side : trueEdge H x y) {i : K}
    (hx : x ∈ P i) (hz : z ∈ segment ℝ x y) (mem : z ∈ P i)
    (c : trueCorner (P i) z) (ne : x ≠ z) : trueEdge (P i) x z := by
  obtain ⟨_,_,e,h⟩ := B.arm_contains w a three thin count side hx hz mem
  exact ((e.2.2.2.2 z h c).resolve_left ne.symm).symm ▸ e

end Tiling

end
end PolygonDissection.Research.RowGraph
