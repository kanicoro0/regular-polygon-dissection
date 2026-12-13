import PolygonDissection.Research.RowGraph.FullSide
import PolygonDissection.Research.RowGraph.Motion

/-! # Entering along a boundary edge

An initial portion of a ray into a convex host remains inside
when its target is shifted parallel to the edge. At a point inside
an owned edge, the same ray enters its owner. These statements
are local, so the owner itself need not be convex.
-/
namespace PolygonDissection.Research.RowGraph
open Set Filter ProblemStatement LeafRigidCorners LeafTrueEdges ProblemNormalization
open scoped Classical
noncomputable section


/-- An open ray near its initial point, parameterized affinely. -/
def Enters {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) (p q : E) : Prop :=
  ∀ᶠ t : ℝ in nhdsWithin (0:ℝ) (Ioi 0), AffineMap.lineMap p q t ∈ interior A

/-- At a point inside a chord one can aim at any point on a
parallel line through an interior point. Only an initial subsegment
is asserted to be inside. -/
theorem enters_parallel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Set E} (cv : Convex ℝ H)
    {a b c p : E} (oa : a ∈ interior H) (hb : b ∈ H) (hc : c ∈ H)
    (hp : p ∈ openSegment ℝ b c) (r : ℝ) : Enters H p (a + r • (c-b)) := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨s,hs,rfl⟩ := hp
  let w (t : ℝ) := s + t*r/(1-t)
  have ww : Tendsto w (nhdsWithin (0:ℝ) (Ioi 0)) (nhds s) := by
    have cw : ContinuousAt w 0 := by unfold w; fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt,w] using cw.continuousWithinAt (s := Ioi 0)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,ww.eventually (isOpen_Ioo.eventually_mem hs)]
    with t ht hw
  have e := cv.segment_subset hb hc
    (show AffineMap.lineMap b c (w t) ∈ segment ℝ b c by
      rw [segment_eq_image_lineMap]
      exact ⟨_,Ioo_subset_Icc_self hw,rfl⟩)
  apply cv.openSegment_self_interior_subset_interior e oa
  rw [openSegment_eq_image_lineMap]
  refine ⟨t,ht,?_⟩
  have h : 1-t ≠ 0 := (sub_pos.mpr ht.2).ne'
  simp only [w,AffineMap.lineMap_apply_module,smul_add,smul_sub,smul_smul]
  rw [mul_sub (1-t) 1 _,mul_one,mul_add (1-t) s _,mul_div_cancel₀ _ h]
  module

theorem Enters.separate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} {p q : E} (h : Enters K p q) (j : Enters L p q)
    (d : Disjoint (interior K) (interior L)) : False := by
  obtain ⟨_,i,j⟩ := (Eventually.and h j).exists
  exact Set.disjoint_left.mp d i j

theorem Enters.avoids {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} {p q : E} (h : Enters K p q)
    (d : Disjoint (interior K) L) (c : segment ℝ p q ⊆ L) : False := by
  obtain ⟨r,m,hr⟩ := (Eventually.and h
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)))).exists
  rw [segment_eq_image_lineMap] at c
  exact Set.disjoint_left.mp d m (c ⟨r,Ioo_subset_Icc_self hr,rfl⟩)

namespace Tiling
open LeafRawPlacement CommonEdgeOwners
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane} {i : K}
    (B : Tiling H P) (w : Raw (withExterior H P)) {a b c p : Plane}

include B w

/-- In the relative interior of an owned boundary edge the piece
and the host agree in a whole neighbourhood. -/
theorem same_near (e : trueEdge (P i) b c)
    (path : segment ℝ b c ⊆ frontier H) (hp : p ∈ openSegment ℝ b c) :
    H =ᶠ[nhds p] P i := by
  have away : ∀ᶠ z in nhds p, ∀ j : K, z ∈ P j → i = j := by
    apply eventually_all.mpr
    intro j
    by_cases s : i = j
    · exact Eventually.of_forall (fun _ _ => s)
    have out : p ∉ P j := by
      intro m
      rcases B.no_intrusion w s e path (openSegment_subset_segment _ _ _ hp) m with rfl|rfl
      · exact e.1 (left_mem_openSegment_iff.mp hp)
      exact e.1 (right_mem_openSegment_iff.mp hp)
    filter_upwards [(B.pieces j).1.isClosed.isOpen_compl.mem_nhds out] with z hz
    exact fun h => (hz h).elim
  filter_upwards [away] with z hz
  apply propext
  refine ⟨fun h => ?_,fun h => B.piece_subset i h⟩
  obtain ⟨j,m⟩ := mem_iUnion.mp (B.cover.symm ▸ h)
  rwa [hz j m]

theorem enters_side (e : trueEdge (P i) b c)
    (path : segment ℝ b c ⊆ frontier H) (hp : p ∈ openSegment ℝ b c)
    (ha : a ∈ interior H) (r : ℝ) :
    Enters (P i) p (a + r • (c-b)) := by
  have germ : ∀ᶠ z in nhds p, H =ᶠ[nhds z] P i :=
    eventually_eventually_nhds.mpr (B.same_near w e path hp)
  let f := AffineMap.lineMap (k := ℝ) p (a + r • (c-b))
  have cts : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds p) := by
    simpa [f,ContinuousWithinAt] using
      (f.continuous_of_finiteDimensional.continuousWithinAt (s := Ioi 0) (x := 0))
  have sub := path.trans B.host.1.isClosed.frontier_subset
  have h := enters_parallel B.convex ha (sub (left_mem_segment ..)) (sub (right_mem_segment ..)) hp r
  filter_upwards [cts.eventually germ,h] with t ht st
  exact ht.mem_interior_iff.mp st

end Tiling

/-- Read a one-sided approach after transporting a boundary edge
from another placement, including a possible reflection. -/
theorem Tiling.enters_image {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
    (B : Tiling H P) (w : LeafRawPlacement.Raw (CommonEdgeOwners.withExterior H P))
    {i : K} {R : Set Plane} {a b c p : Plane} (g : RigidMotion)
    (place : g.toEquiv '' R = P i)
    (e : trueEdge (P i) (g.toEquiv b) (g.toEquiv c))
    (path : segment ℝ (g.toEquiv b) (g.toEquiv c) ⊆ frontier H)
    (hp : p ∈ openSegment ℝ b c) (ha : g.toEquiv a ∈ interior H) (r : ℝ) :
    Enters R p (a + r • (c-b)) := by
  have po : g.toEquiv p ∈ openSegment ℝ (g.toEquiv b) (g.toEquiv c) := by
    rw [← coe_asAffine,← image_openSegment]
    exact mem_image_of_mem _ hp
  have h := B.enters_side w e path po ha r
  let F := scaleHomeomorph g.toEquiv 1 one_ne_zero (rigid_scale g)
  have eq : g.toEquiv '' interior R = interior (P i) := by
    rw [← place]; exact F.image_interior R
  filter_upwards [h] with t ht
  rw [← eq,← coe_asAffine] at ht
  have z : asAffine g a + r • (asAffine g c - asAffine g b) =
      asAffine g (a + r • (c-b)) := by
    rw [add_comm a]
    change _ = asAffine g (r • (c -ᵥ b) +ᵥ a)
    rw [AffineMap.map_vadd,map_smul,AffineMap.linearMap_vsub]
    exact add_comm ..
  rw [z,← AffineMap.apply_lineMap,coe_asAffine] at ht
  exact (g.toEquiv.injective.mem_set_image).mp ht

end
end PolygonDissection.Research.RowGraph
