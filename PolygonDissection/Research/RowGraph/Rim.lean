import PolygonDissection.Research.RowGraph.Sector

/-! # Classification before deleting the exterior edges

A full row lies on the boundary iff it contains an exterior
edge. In that case the exterior edge constitutes an entire
bank and all the pieces traverse the opposite bank. Propagation
uses only the two intervals at a joint and convexity of the host.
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

/-- A property of the actual segment, including its endpoints. -/
def Rim (i : X) := segment ℝ (w.edges.p i) (w.edges.q i) ⊆ frontier H

theorem rim_flag (i : X) (b : Bool) : Outer w (i,b) ↔ Rim w i := by
  cases b
  · rfl
  change segment ℝ (w.edges.q i) (w.edges.p i) ⊆ frontier H ↔ _
  rw [segment_symm];rfl

include B

theorem exterior_rim {i : X} (ext : w.edges.owner i = none) : Rim w i := by
  have hf := (w.edges.edge i).2.2.2.1
  rw [ext, Secant.outside_frontier B.host] at hf
  exact hf

theorem edge_mem (i : X) : w.edges.p i ∈ H ∧ w.edges.q i ∈ H := by
  by_cases e : w.edges.owner i = none
  · have m := (B.exterior_rim w e).trans B.host.1.isClosed.frontier_subset
    exact ⟨m (left_mem_segment ..),m (right_mem_segment ..)⟩
  obtain ⟨j,f⟩ := Option.ne_none_iff_exists'.mp e
  have m := (w.edges.edge i).2.2.2.1
  rw [f] at m
  have p : P j ⊆ H := B.cover ▸ subset_iUnion P j
  have u := (m.trans (B.pieces j).1.isClosed.frontier_subset).trans p
  exact ⟨u (left_mem_segment ..),u (right_mem_segment ..)⟩

theorem dichotomy (i : X) : Rim w i ∨ openSegment ℝ (w.edges.p i) (w.edges.q i) ⊆ interior H :=
  chord_dichotomy B.convex (B.edge_mem w i).1 (B.edge_mem w i).2

theorem rim_iff (i : X) :
    Rim w i ↔ ¬ openSegment ℝ (w.edges.p i) (w.edges.q i) ⊆ interior H := by
  refine ⟨fun r into => ?_,or_iff_not_imp_right.mp (B.dichotomy w i)⟩
  have hz : (1/2 : ℝ) • w.edges.p i + (1/2 : ℝ) • w.edges.q i ∈
      openSegment ℝ (w.edges.p i) (w.edges.q i) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  exact (r (openSegment_subset_segment ℝ _ _ hz)).2 (into hz)

omit B in
/-- A straight joint is strictly between the other two endpoints. -/
theorem straight_between {x : X} (mark : ¬ Fold w h x) :
    w.edges.q x ∈ openSegment ℝ (w.edges.p x) (w.edges.q (σ x)) := by
  obtain ⟨r,hr,eq⟩ := straight_ratio w h x mark
  unfold chord at eq
  rw [follow_point] at eq
  have b : 0 < 1 + r := by positivity
  let t := (1+r)⁻¹
  have t0 : 0 < t := inv_pos.mpr b
  have t1 : t < 1 := (inv_lt_one₀ b).mpr (by linarith)
  refine ⟨1-t,t,sub_pos.mpr t1,t0,sub_add_cancel ..,?_⟩
  refine (LeafRawBridge.mix_eq_edgePoint _ _ t).trans ?_
  apply vector_inj (w.edges.p x)
  rw [vector_edgePoint,← vector_add _ (w.edges.q x),eq,← one_add_mul,← mul_assoc]
  have z : (1:ℂ) + r ≠ 0 := by exact_mod_cast b.ne'
  simp [t,z]

/-- At a straight joint on the boundary both intervals belong to the
same supporting face. The entire chord through the joint is exposed. -/
theorem straight_rim {x : X} (mark : ¬ Fold w h x) (hp : w.edges.q x ∈ frontier H) :
    Rim w x ∧ Rim w (σ x) := by
  have mid := straight_between w h mark
  have line := (chord_dichotomy B.convex (B.edge_mem w x).1 (B.edge_mem w (σ x)).2).resolve_right
    (fun m => hp.2 (m mid))
  have m := openSegment_subset_segment ℝ _ _ mid
  rw [Rim,Rim,follow_point]
  exact ⟨((convex_segment _ _).segment_subset (left_mem_segment ..) m).trans line,
    ((convex_segment _ _).segment_subset m (right_mem_segment ..)).trans line⟩

theorem rim_at_mark {x : X} (mark : ¬ Fold w h x) (hp : w.edges.q x ∈ frontier H) :
    Rim w x := (B.straight_rim w h mark hp).1

/-- A fold on the boundary overlaps in positive length. The bend
has exactly two owners on that subsegment, one the exterior. -/
theorem rim_bend {i : X} (r : Rim w i) (f : Fold w h i) :
    Rim w (σ i) ∧ (w.edges.owner i = none ∨ w.edges.owner (σ i) = none) := by
  have ha := (germ_ray w (i,true)).trans
    (congrArg (fun a => (ray D a).arg) ((fold_iff_germ w h i).mp f))
  have hd : (vector (w.edges.q i) (w.edges.p i)).arg =
      (vector (w.edges.p (σ i)) (w.edges.q (σ i))).arg := ha.trans (first_ray w _).symm
  unfold Rim at r
  rw [← follow_point w h i] at hd r
  obtain ⟨z,hz,hs⟩ := openSegments_meet (a := w.edges.p (σ i))
    (b := w.edges.p i) (by rw [follow_point]; exact (w.edges.edge _).1.symm)
    (w.edges.edge _).1 hd
  rw [segment_symm] at r
  constructor
  · exact (B.rim_iff w _).mpr (fun into => (r (openSegment_subset_segment ℝ _ _ hz)).2 (into hs))
  have ne : w.edges.p (σ i) ≠ z := by
    rintro e
    rw [← e] at hs
    exact (w.edges.edge _).1 (left_mem_openSegment_iff.mp hs)
  obtain ⟨x,hx,off⟩ := LeafOverlapGeometry.segment_avoids_finite w.vertices _ _ ne
  have sub := (convex_segment _ _).segment_subset (left_mem_segment ..)
    (openSegment_subset_segment ℝ _ _ hz) hx
  have far := (convex_segment _ _).segment_subset (left_mem_segment ..)
    (openSegment_subset_segment ℝ _ _ hs) hx
  have left : x ∈ segment ℝ (w.edges.p i) (w.edges.q i) := by
    rwa [segment_symm,← follow_point]
  have out : x ∈ withExterior H P none :=
    (B.closed _).frontier_subset (by rw [Secant.outside_frontier B.host]; exact r sub)
  exact (B.two_owners w x off _ _ none (follow_owner w h i).symm
    ((B.closed _).frontier_subset ((w.edges.edge i).2.2.2.1 left))
    ((B.closed _).frontier_subset ((w.edges.edge (σ i)).2.2.2.1 far)) out).imp Eq.symm Eq.symm

theorem rim_next {i : X} (r : Rim w i) : Rim w (σ i) := by
  by_cases f : Fold w h i
  · exact (B.rim_bend w h r f).1
  exact (B.straight_rim w h f (r (right_mem_segment ..))).2

theorem rim_same {i j : X} (eq : (σ).SameCycle i j) : Rim w i ↔ Rim w j :=
  ⟨fun r => along_cycle eq r (fun _ _ => B.rim_next w h),
    fun r => along_cycle eq.symm r (fun _ _ => B.rim_next w h)⟩

theorem rim_fold {i : X} (r : Rim w i) :
    Fold w h i ↔ w.edges.owner i = none ∨ w.edges.owner (σ i) = none := by
  constructor
  · exact fun f => (B.rim_bend w h r f).2
  · intro e
    apply fold_of_all_true w h i
    apply B.sharp w
    rcases e with e|e
    · exact B.corner_out w _ e
    · rw [← follow_point]
      exact B.corner_in w _ e

theorem rim_cycle {i : X} :
    Rim w i ↔ ∃ e, (σ).SameCycle i e ∧ w.edges.owner e = none := by
  refine ⟨fun hi => ?_,fun ⟨e,s,he⟩ => (B.rim_same w h s).mpr (B.exterior_rim w he)⟩
  obtain ⟨A⟩ := charts_exist w h
  obtain ⟨x,_,sx,_,_,_,_,fold⟩ := A.order i
  have f := (fold x sx).mpr (.inl rfl)
  rcases (B.rim_fold w h ((B.rim_same w h sx).mp hi)).mp f with e|e
  · exact ⟨x,sx,e⟩
  exact ⟨σ x,sameCycle_apply_right.mpr sx,e⟩

theorem exterior_unique {i j : X} (s : (σ).SameCycle i j)
    (hi : w.edges.owner i = none) (hj : w.edges.owner j = none) : i = j := by
  obtain ⟨A⟩ := charts_exist w h
  obtain ⟨x,y,_,_,_,_,_,fold⟩ := A.order i
  have fi := (fold i .rfl).mp ((B.rim_fold w h (B.exterior_rim w hi)).mpr (.inl hi))
  have fj := (fold j s).mp ((B.rim_fold w h (B.exterior_rim w hj)).mpr (.inl hj))
  have prev : (σ).SameCycle i ((σ).symm i) := sameCycle_inv_apply_right.mpr .rfl
  have hp : w.edges.owner (σ ((σ).symm i)) = none := by rw [Equiv.apply_symm_apply,hi]
  have fp := (fold _ prev).mp ((B.rim_fold w h
    ((B.rim_same w h prev).mp (B.exterior_rim w hi))).mpr (.inr hp))
  have a : (σ).symm i ≠ i := fun e => follow_owner w h _ (hp.trans (by rw [e,hi]))
  have b : (σ).symm i ≠ j := fun e => follow_owner w h _ (hp.trans (by rw [e,hj]))
  rcases fp with e|e
  · exact (fi.resolve_left (fun c => a (e.trans c.symm))).trans
      (fj.resolve_left (fun c => b (e.trans c.symm))).symm
  · exact (fi.resolve_right (fun c => a (e.trans c.symm))).trans
      (fj.resolve_right (fun c => b (e.trans c.symm))).symm

theorem rim_bank (A : Charts w h) {i : X} (r : Rim w i) :
    Up (σ) A.pos i ↔ w.edges.owner i ≠ none := by
  obtain ⟨e,ie,he⟩ := (B.rim_cycle w h).mp r
  obtain ⟨j,ej,hj,dn⟩ := A.outer e he
  rw [← A.finish] at dn
  apply along_cycle (ie.trans ej).symm
    (P := fun x => Up (σ) A.pos x ↔ w.edges.owner x ≠ none)
  · exact iff_of_false (not_lt.mpr dn.le) (not_not.mpr hj)
  intro k jk ih
  have ff := (A.fold_iff k).symm.trans
    (B.rim_fold w h ((B.rim_same w h jk).mp (B.exterior_rim w hj)))
  have own := follow_owner w h k
  by_cases k0 : w.edges.owner k = none
  · have up : ¬ Up (σ) A.pos k := fun u => ih.mp u k0
    have v := ff.mpr (.inl k0)
    exact iff_of_true (by by_contra dn; exact v (propext (iff_of_false up dn))) (k0 ▸ own)
  · have up := ih.mpr k0
    refine ⟨fun u e => ff.mpr (.inr e) (propext (iff_of_true up u)),fun ne => ?_⟩
    have eq : Up (σ) A.pos k = Up (σ) A.pos (σ k) := by
      by_contra n
      exact ne ((ff.mp n).resolve_left k0)
    exact eq.mp up
end Tiling

end
end PolygonDissection.Research.RowGraph
