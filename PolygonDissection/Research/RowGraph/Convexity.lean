import PolygonDissection.Research.RowGraph.LoopSupport
import PolygonDissection.Research.RowGraph.FaceCurvature

/-! # Convexity from measured angles -/
namespace PolygonDissection.Research.RowGraph
open Aligned Set ProblemStatement LeafRawPlacement LeafRigidCorners LeafProjectedArea
open LocalPolygonGeometry CellOwnerWitness DirectedCells GeometricSubdivision
open CellAngularFiber CellOrientation
open Equiv Finset
open scoped Classical BigOperators Real
noncomputable section
namespace Secant

open Filter
open scoped Topology

/-- A compact, regular closed planar region is convex if its
frontier has a supporting line at every point. Only the frontier
is tested against these lines. -/
theorem convex_of_support {H : Set Plane} (c : IsCompact H) (r : closure (interior H) = H)
    (supports : ∀ x ∈ frontier H, ∃ a b, a ≠ b ∧ signedLine a b x = 0 ∧
      ∀ y ∈ frontier H, signedLine a b y ≤ 0) : Convex ℝ H := by
  suffices Convex ℝ (interior H) by exact r ▸ this.closure
  apply convex_iff_segment_subset.mpr
  intro u hu v hv
  have avoid : Disjoint (segment ℝ u v) (frontier H) := by
    apply Set.disjoint_left.mpr
    intro x hx h
    obtain ⟨a,b,ne,z,t⟩ := supports x h
    obtain ⟨w,dir⟩ := normal ne
    have boost (p) (hp : p ∈ interior H) : ∃ y ∈ H, signedLine a b p < signedLine a b y := by
      obtain ⟨s,i,j⟩ := ((shift_near w isOpen_interior hp).and
        (show ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0), 0 < s from self_mem_nhdsWithin)).exists
      refine ⟨_,interior_subset i,?_⟩
      rw [offset]
      exact lt_add_of_pos_right _ (mul_pos j dir)
    have cont : Continuous (signedLine a b) := by unfold signedLine AffineSectorTransport.det; fun_prop
    obtain ⟨p,hp,m⟩ := c.exists_isMaxOn (nonempty_of_mem (interior_subset hu)) cont.continuousOn
    have bnd : p ∈ frontier H := by
      rw [c.isClosed.frontier_eq]
      refine ⟨hp, fun inside => ?_⟩
      obtain ⟨y,h,l⟩ := boost _ inside
      exact not_lt.mpr (m h) l
    have neg (q) (hq : q ∈ interior H) : q ∈ flank a b false := by
      obtain ⟨y,h,l⟩ := boost _ hq
      exact l.trans_le ((m h).trans (t _ bnd))
    have k : signedLine a b x < 0 :=
      (flank_convex a b false).segment_subset (neg _ hu) (neg _ hv) hx
    exact k.ne z
  exact (RegularClosedFromSectors.side_dichotomy H _ c.isClosed
    (convex_segment u v : Convex ℝ _).isPreconnected avoid).resolve_right
    fun no => no (left_mem_segment ..) (interior_subset hu)

/-- A boundary covered by the steps of a single clockwise circuit.
The circuit need not be simple when its total turn is known. -/
theorem convex_of_cycle {H : Set Plane} (c : IsCompact H) (r : closure (interior H) = H)
    {X : Type*} [Fintype X] {σ : Perm X} (p : X → Plane)
    (cyc : σ.IsCycleOn (↑(univ : Finset X)))
    (ne : ∀ i, p i ≠ p (σ i))
    (cover : ∀ x ∈ frontier H, ∃ i, x ∈ edgeSet (p i) (p (σ i)))
    (right : ∀ i, bend σ (coord ∘ p) i ≤ 0)
    (turn : ∑ i, bend σ (coord ∘ p) i = -(2 * π)) : Convex ℝ H := by
  apply convex_of_support c r
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  refine ⟨_,_,ne i,on_line hi,?_⟩
  have l (j) : signedLine (p i) (p (σ i)) (p j) ≤ 0 := by
    have f := loop_support cyc (fun k => coord_injective.ne (ne k).symm) right turn i j
    simp [Function.comp,coord] at f
    unfold signedLine AffineSectorTransport.det
    dsimp
    linarith only [f]
  intro y hy
  obtain ⟨j,t,⟨a,b⟩,rfl⟩ := cover y hy
  refine le_trans (le_of_eq ?_) (add_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr b) (l j)) (mul_nonpos_of_nonneg_of_nonpos a (l (σ j))))
  unfold signedLine AffineSectorTransport.det edgePoint
  dsimp
  ring

open CellFaceOrder CommonEdgeOwners LeafAngleSupply CellEdgeGraph
/-- For the exterior face the angle condition is the local converse
to `Tiling.exterior_angle`. -/
theorem convex_of_exterior {K : Type*} [Fintype K] {H : Set Plane}
    {P : K → Set Plane} (s : SimplePolygon H) (w : Raw (withExterior H P))
    (angles : ∀ x : FaceStops w none, π ≤ rawAngle w.data x.val.val) : Convex ℝ H := by
  let D := w.data
  let p (i : FaceCell (w.s none)) := D.start ⟨none,i⟩
  have right (j) : π - rawAngle D ⟨none,j⟩ ≤ 0 := by
    rw [sub_nonpos]
    by_cases h : trueCorner (withExterior H P none) (p j)
    · exact angles ⟨⟨⟨none,j⟩,h⟩,rfl⟩
    exact ((flat_iff D w.vertices w.size w.distinct w.boundary w.intersections
      w.exactParams w.vertex_mem ⟨none,j⟩).mp h).ge
  refine convex_of_cycle s.1 (simple_regular _ s) p (vertex_cycle D none) ?_ ?_ ?_ ?_
  · intro i
    change D.start _ ≠ D.start (D.phi ⟨none,i⟩)
    rw [D.phi_endpoint]
    exact D.nondegenerate _ _
  · intro x hx
    rw [← outside_frontier s (P := P)] at hx
    obtain ⟨⟨i,j⟩,rfl,t⟩ := LocalRotationCover.boundary_cell_cover _ _ _ _
      w.vertices w.boundary w.exactParams w.vertex_mem none x hx
    rw [occurrence_support D] at t
    refine ⟨j,?_⟩
    change x ∈ edgeSet _ (D.start (D.phi ⟨none,j⟩))
    rwa [D.phi_endpoint]
  · intro j
    exact (curvature D none j).symm.trans_le (right j)
  have t := total D w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem none
  unfold curvatureSum at t
  rw [abs_of_nonpos (sum_nonpos (fun j _ => right j))] at t
  change ∑ i, bend (D.face none) (vertices D none) i = _
  simp_rw [← curvature]
  exact neg_eq_iff_eq_neg.mp t

end Secant

variable {H : Set Plane} {m : ℕ}

/-- Saturation of the turn bound forces convexity even at unequal side lengths. -/
theorem TurnBound.convex (h : TurnBound H m) (s : SimplePolygon H) (hm : 0 < m)
    (count : Nat.card {p // trueCorner H p} ≤ m) : Convex ℝ H := by
  obtain ⟨w,_,_,_,turn⟩ := h.exterior s hm count
  apply Secant.convex_of_exterior s w
  intro x
  rw [turn]
  exact le_add_of_nonneg_right (by positivity)

theorem Equiangular.convex (h : Equiangular H m) (s : SimplePolygon H) : Convex ℝ H :=
  h.turnBound.convex s (lt_of_lt_of_le (by decide : 0 < 3) h.size) h.count.le

end
end PolygonDissection.Research.RowGraph
