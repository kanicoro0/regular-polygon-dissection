import PolygonDissection.Research.RowGraph.ClosedCorners
import PolygonDissection.Research.RowGraph.DiameterCut
import PolygonDissection.Research.RowGraph.InscribedPiece
import PolygonDissection.Research.RowGraph.TriangleCone

/-! # No diameter can be a piece edge

A half-rim on one piece forces an extreme aperture at one
end of the diameter. Its four boundary edges then close up.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}

theorem ends {H : Set Plane} (s : SimplePolygon H) (e : trueEdge H x y) : x ∈ H ∧ y ∈ H :=
  ⟨s.1.isClosed.frontier_subset e.2.1.1,s.1.isClosed.frontier_subset e.2.2.1.1⟩

include D pos eq three

theorem extremal (ap : T a t ∈ P k) (im : (f k).toEquiv (T a t) = V i)
    (x y : Fin 6) (n : i ≠ x) (m : i ≠ y)
    (hx : V x ∈ Q k) (hy : V y ∈ Q k) (l : sqDist (V x) (V y) = 3) :
    trueEdge (Q k) (V i) (V x) := by
  have e := (chord D pos ap im hx hy (unit x) (unit y) l).2
  exact wall D pos eq three ap im hx hy (at_vertex _) (v_inj.ne n) (v_inj.ne m.symm) e

omit eq in
theorem no_four {a b c d : Fin 6}
    (ab : trueEdge (Q k) (V a) (V b)) (bc : trueEdge (Q k) (V b) (V c))
    (cd : trueEdge (Q k) (V c) (V d)) (da : trueEdge (Q k) (V d) (V a))
    (ac : a ≠ c) (bd : b ≠ d) : False := by
  obtain ⟨p,h,n⟩ := D.new_corner_six (triangle_regular pos).2.2
    hexagon_regular.2.2 (by decide) three k
  apply n
  rcases Tiling.quadrilateral D.s ab bc cd da (v_inj.ne ac) (v_inj.ne bd) h with
    rfl|rfl|rfl|rfl <;> exact at_vertex _

/-- A diameter and a long chord from each end force a true edge.
The endpoints need only belong to the piece. -/
theorem forced_diameter {u v : Fin 6}
    (left : V i ∈ Q k) (right : V j ∈ Q k) (x : V u ∈ Q k) (y : V v ∈ Q k)
    (span : sqDist (V j) (V i) = 4)
    (l : sqDist (V u) (V i) = 3) (r : sqDist (V j) (V v) = 3) :
    trueEdge (Q k) (V i) (V j) := by
  obtain ⟨t,ap⟩ := assigned D pos eq three k
  have n : j ≠ i := by rintro rfl; simp [sqDist] at span
  rcases diameter D pos ap rfl right left (unit _) (unit _) span with e|e
  · have m : j ≠ u := by rintro rfl; linarith
    exact RegularHull.reverse (extremal D pos eq three ap e.symm _ _ n m
      left x ((dist_comm ..).trans l))
  have m : i ≠ v := by rintro rfl; linarith
  exact extremal D pos eq three ap e.symm _ _ n.symm m right y r

theorem no_three
    (ab : trueEdge (Q k) (V i) (V (i+1))) (bc : trueEdge (Q k) (V (i+1)) (V (i+2)))
    (cd : trueEdge (Q k) (V (i+2)) (V (i+3))) : False := by
  obtain ⟨a,b⟩ := ends (D.right.pieces k) ab
  obtain ⟨c,d⟩ := ends (D.right.pieces k) cd
  have r := long (i+1)
  rw [add_assoc,show (1:Fin 6)+2 = 3 by decide] at r
  have e := forced_diameter D pos eq three a d c b (diam i) (long i) r
  exact no_four D pos three ab bc cd (RegularHull.reverse e)
    (by rw [Ne,left_eq_add]; decide) (by rw [Ne,add_right_inj]; decide)

theorem no_diameter (cut : trueEdge (Q k) (V i) (V (i+3))) : False := by
  obtain ⟨_,_,a,b,c⟩ := three_sides D.right three cut
  exact no_three D pos eq three a b c

end
end PolygonDissection.Research.RowGraph.Hex
