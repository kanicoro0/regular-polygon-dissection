import PolygonDissection.Research.RowGraph.RimEnds
import PolygonDissection.Research.RowGraph.FullSide
import PolygonDissection.Research.RowGraph.BoundaryValue

/-! # Physical lengths, corners and open joints at saturation -/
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

open Finset
local notation "F" => Loose w

open ProblemNormalization

theorem span_pos (x : F) : 0 < span w x := by
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (by unfold sqDist; positivity)
    (fun e => (w.edges.edge x.val).1 (eq_of_sqDist_eq_zero e.symm))

omit [Fintype K] in
theorem span_sum {p q r : Plane} (h : q ∈ segment ℝ p r) :
    Real.sqrt (sqDist p q) + Real.sqrt (sqDist q r) = Real.sqrt (sqDist r p) := by
  obtain ⟨u,v,hu,hv,s,rfl⟩ := h
  rw [show u=1-v by linarith,← mix_eq_smul,
    show sqDist p (mix p r v) = sqDist (mix p r v) p by unfold sqDist;ring,
    sqDist_mix_left,sqDist_mix_right,
    show sqDist r p = sqDist p r by unfold sqDist;ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hv,
    Real.sqrt_sq (by linarith : 0 ≤ 1-v)]
  ring

def cornerEnd (b : Bool) : Side w ≃ ↥(corners w) :=
  if b then sideCorners w B else (faceStep w none).trans (sideCorners w B)

theorem corner_end_eq (s : Side w) (b : Bool) :
    (B.cornerEnd w b s).val = extreme w s b := by cases b <;> rfl

include B

theorem extreme_unique {s t : Side w} {b} (e : extreme w s b = extreme w t b) : s = t :=
  (B.cornerEnd w b).injective (Subtype.ext (by rw [corner_end_eq,corner_end_eq,e]))

theorem seam_joint {s : Side w} (split : s ∈ splitSides w h) : Joint H P (seam w h s) := by
  have hl : (σ).SameCycle s.val (lead w h s) := sameCycle_apply_right.mpr .rfl
  have hr := sameCycle_apply_right.mpr hl
  obtain ⟨i,u⟩ := Option.ne_none_iff_exists'.mp (B.chain_real w h hl (lead_ne w h s))
  obtain ⟨j,v⟩ := Option.ne_none_iff_exists'.mp (B.chain_real w h hr ((mem_split w h).mp split))
  refine ⟨((B.rim_same w h hl).mp (B.exterior_rim w s.property)) (right_mem_segment ..),i,j,
    fun e => follow_owner w h _ (v.trans ((congrArg some e.symm).trans u.symm)),
    B.step_inside w u (right_mem_segment ..),?_⟩
  unfold seam
  rw [← follow_point w h]
  exact B.step_inside w v (left_mem_segment ..)

variable (sat : (splitSides w h).card = (marks w).card)

include sat in
theorem seam_onto {p} (hp : p ∈ marks w) :
    ∃ s ∈ splitSides w h, seam w h s = p := by
  have eq : (splitSides w h).image (seam w h) = marks w := by
    apply Finset.eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ hx => B.seam_mark w h hx
    rw [card_image_iff.mpr (fun _ tx _ ty => B.seam_unique w h tx ty),sat]
  rw [← eq] at hp
  exact mem_image.mp hp

variable {L : ℝ} (a : Equilateral H L) {s : Side w}
include a

theorem span_single (one : s ∉ splitSides w h) (b : Bool) :
    span w (nearEnd w h s b) = L := by
  have e := (gap_reset w h s).1
  have f := (gap_reset w h s).2
  change w.edges.p (nearEnd w h s false).val = _ at f
  rw [single_end w h one false true] at f
  rw [single_end w h one b true,span,f]
  change Real.sqrt (sqDist _ (w.edges.q (gap w h s).val)) = L
  rw [e]
  exact a.length _ _ (RegularHull.reverse (B.true_side w s.property))

include sat

theorem span_pair (split : s ∈ splitSides w h) (b : Bool) :
    span w (nearEnd w h s b) + span w (nearEnd w h s (!b)) = L := by
  suffices g : span w (nearEnd w h s false) + span w (nearEnd w h s true) = L by
    cases b
    · exact g
    exact (add_comm ..).trans g
  have m : seam w h s ∈ segment ℝ (w.edges.q s.val) (w.edges.p s.val) := by
    rw [seam,← follow_point w h (lead w h s)]
    exact B.step_segment w h (s := s) (sameCycle_apply_right.mpr (sameCycle_apply_right.mpr .rfl))
  have u : w.edges.p (nearEnd w h s false).val = _ := (gap_reset w h s).2
  have v : w.edges.q (nearEnd w h s true).val = _ := (gap_reset w h s).1
  have f : w.edges.p (nearEnd w h s true).val = seam w h s := B.inner_foot w h sat split true
  have d : w.edges.q (nearEnd w h s false).val = seam w h s := B.inner_foot w h sat split false
  rw [span,span,u,v,d,f,span_sum m]
  exact a.length _ _ (B.true_side w s.property)

theorem span_bound (i : F) : span w i ≤ L := by
  obtain ⟨s,b,rfl⟩ := B.every_interval w h sat i
  by_cases m : s ∈ splitSides w h
  · exact le_of_lt ((lt_add_of_pos_right _ (span_pos w _)).trans_eq (B.span_pair w h sat a m b))
  exact (B.span_single w h a m _).le

omit sat a in
include w h in
theorem rim_interval {i : K} {p q : Plane} (e : trueEdge (P i) p q)
    (r : segment ℝ p q ⊆ frontier H) :
    ∃ x : F, span w x = Real.sqrt (sqDist p q) ∧
      LeafActualCongruence.sameEnds (w.edges.p x.val) (w.edges.q x.val) p q := by
  obtain ⟨d,o,dire⟩ := w.edges.covers (some i) _ _ e
  have m : Rim w d := by
    rcases dire with ⟨a,b⟩|⟨a,b⟩
    · rwa [Rim,a,b]
    rwa [Rim,a,b,segment_symm]
  obtain ⟨j,u,ext⟩ := (B.rim_cycle w h).mp m
  have real : ¬ Exterior w (d,true) := by rw [Exterior];simp [o]
  let x : F := ⟨d,real,free_along w h u.symm (fun v => v.1 ext)⟩
  refine ⟨x,?_,dire⟩
  change Real.sqrt (sqDist (w.edges.p d) (w.edges.q d)) = _
  rcases dire with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,show sqDist q p = sqDist p q by unfold sqDist;ring]

end Tiling

end
end PolygonDissection.Research.RowGraph
