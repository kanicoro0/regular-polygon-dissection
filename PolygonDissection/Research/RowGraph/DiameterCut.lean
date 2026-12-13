import PolygonDissection.Research.RowGraph.Barrier
import PolygonDissection.Research.RowGraph.CircleGap

/-! # The rim on one side of a diameter

The sign function is a linear combination of two hexagonal
coordinates. The proof needs no choice of a horizontal direction.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

def height (i : Fin 6) (p : Plane) := 2*dot (V (i+1)) p - dot (V i) p

theorem height_neg (i : Fin 6) (p : Plane) : height (i+3) p = -height i p := by
  rw [height,height,add_right_comm i,minus,minus]
  simp [dot]; ring

theorem height_values (i : Fin 6) :
    height i (V i) = 0 ∧ height i (V (i+1)) = 3/2 ∧ height i (V (i+2)) = 3/2 ∧
      height i (V (i+3)) = 0 := by
  have e := plus_one (i+1)
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at e
  simp only [height,unit,dot_comm (V (i+1)) (V i),plus_one,plus_two,e,minus]
  have ng (p q : Plane) : dot p (-q) = -dot p q := by simp [dot];ring
  simp only [ng,dot_comm (V (i+1)) (V i),plus_one,unit]
  norm_num

theorem on_axis {u v z : Plane} (hu : dot u u = 1) (hv : dot v v = 1)
    (uv : dot u v = 1/2) (h : 2 * dot v z - dot u z = 0)
    (hz : dot z z ≤ 1) : z ∈ segment ℝ u (-u) := by
  have e := gram u v z
  rw [hu,hv,uv,show dot u z = 2*dot v z by linarith] at e
  have q : dot z z = dot u z ^ 2 := by
    rw [show dot u z = 2*dot v z by linarith]
    linarith
  have lo : -1 ≤ dot u z := by nlinarith [sq_nonneg (dot u z + 1)]
  have hi : dot u z ≤ 1 := by nlinarith [sq_nonneg (dot u z - 1)]
  refine ⟨(1 + dot u z)/2,(1 - dot u z)/2,by linarith,by linarith,by ring,?_⟩
  apply ProblemNormalization.eq_of_sqDist_eq_zero
  set t := dot u z
  have f : sqDist (((1+t)/2) • u + ((1-t)/2) • (-u)) z =
      t^2 * dot u u - 2*t*dot u z + dot z z := by
    simp [sqDist,dot];ring
  rw [f,hu,q]
  unfold t
  ring

theorem on_diameter (i : Fin 6) (m : z ∈ hexagon) (hz : height i z = 0) :
    z ∈ segment ℝ (V i) (V (i+3)) := by
  rw [minus]
  exact on_axis (unit i) (unit _) (plus_one i) hz (disk m)

variable {K : Type*} {Q : K → Set Plane} (B : Tiling hexagon Q)
include B

theorem from_half [Fintype K] {i : Fin 6} {k : K}
    (all : ∀ p ∈ frontier hexagon, 0 < height i p → p ∈ Q k)
    (e : trueEdge hexagon x y)
    (hx : 0 ≤ height i x) (hy : 0 ≤ height i y) (p : 0 < height i x + height i y) :
    trueEdge (Q k) x y := by
  apply B.full_edge hexagon_regular.2.2 e
  rw [← closure_openSegment]
  apply (B.pieces k).1.isClosed.closure_subset_iff.mpr
  intro w hw
  apply all w (e.2.2.2.1 (openSegment_subset_segment _ _ _ hw))
  obtain ⟨a,b,pa,pb,_,rfl⟩ := hw
  rw [show height i (a • x + b • y) = a * height i x + b * height i y by
    simp [height,dot];ring]
  rcases hx.eq_or_lt with t|t
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos pb (by linarith))
  positivity

theorem three_sides [Fintype K] (three : Fintype.card K = 3) {i : Fin 6} {k : K}
    (cut : trueEdge (Q k) (V i) (V (i+3))) :
    ∃ (j : Fin 6) (b : K), trueEdge (Q b) (V j) (V (j+1)) ∧
      trueEdge (Q b) (V (j+1)) (V (j+2)) ∧ trueEdge (Q b) (V (j+2)) (V (j+3)) := by
  obtain ⟨j,b,all⟩ : ∃ (j : Fin 6) (b : K), ∀ p ∈ frontier hexagon, 0 < height j p → p ∈ Q b := by
    have ct : Continuous (height i) := by unfold height dot; fun_prop
    rcases B.one_half three (j := k) ct (fun _ m h => cut.2.2.2.1 (on_diameter i m h))
      with ⟨k,h⟩|⟨k,h⟩
    · exact ⟨i+3,k,fun p hp v => h p hp (by rw [height_neg] at v; linarith)⟩
    exact ⟨i,k,h⟩
  obtain ⟨u,v,w,t⟩ := height_values j
  have a := full_six (j+1)
  have d := full_six (j+2)
  rw [add_assoc,show (1 : Fin 6)+1 = 2 by decide] at a
  rw [add_assoc,show (2 : Fin 6)+1 = 3 by decide] at d
  refine ⟨j,b,from_half B all (full_six j) ?_ ?_ ?_,from_half B all a ?_ ?_ ?_,
    from_half B all d ?_ ?_ ?_⟩ <;> linarith

end
end PolygonDissection.Research.RowGraph.Hex
