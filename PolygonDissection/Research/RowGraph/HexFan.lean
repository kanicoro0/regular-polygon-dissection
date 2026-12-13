import PolygonDissection.Research.RowGraph.UnitBranches
import PolygonDissection.Research.RowGraph.RegularFan
import PolygonDissection.Research.RowGraph.PureTrees

/-! # The two rims of a three-piece square and hexagon must communicate -/
namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (square a) hexagon P Q f) (pos : 0 < a) (eq : 2*a^2 = 3*Real.sqrt 3)
    (three : Fintype.card K = 3)
variable {k : K} {i j : Fin 6}

open Tiling EndpointGeometry Finset

open CornerDeletion LeafComponentBalance LeafPairTransport
local notation "N" => D.wiring pos
variable (sep : (D.wiring pos).Separated)

open Aligned

theorem third_distance {o x y : Plane} (u : ‖vector o x‖ = 1)
    (v : vector o y = Aligned.step 3 * vector o x) : sqDist y x = 3 := by
  have d : coord y - coord x = vector o y - vector o x := by
    rw [vector_diff,vector_diff,sub_sub_sub_cancel_right]
  rw [sq_norm,d,v,← sub_one_mul,norm_mul,u,mul_one,
    unit_distance (u := Aligned.step 3) (rot_norm _),step_three]
  norm_num

include pos eq three in
theorem separated_impossible : ¬(N).Separated := by
  intro h
  obtain ⟨C,mix⟩ := must_mix D pos eq three h
  obtain ⟨B,tree,r,s,e⟩ := unmarked_tree D pos three h mix
  obtain ⟨x,hx,side,fork⟩ := D.hex_branch tree hexagon_regular.2.2.toEquiangular r e s
  obtain ⟨full,ang⟩ := D.hex_angles tree hexagon_regular.2.2.toEquiangular r e hx side fork
  have one (d) (t : D.vertex d = x) : D.slotLength d = 1 :=
    unmarked_length D pos eq three h tree r d ((D.cluster_iff _ _).mpr (by rwa [t]))
  obtain ⟨u,hu,orbit⟩ := D.regular_fan side full ang one
  rw [show rot (2/3*π) = Aligned.step 3 by norm_num [Aligned.step]] at orbit
  obtain ⟨p,hp,t₀⟩ := orbit 0
  obtain ⟨q,hq,t₁⟩ := orbit 1
  obtain ⟨z,hz,t₂⟩ := orbit 2
  rw [pow_zero,one_mul] at t₀
  rw [pow_one] at t₁
  have unit : ‖Aligned.step 3‖ = 1 := rot_norm _
  have pq := third_distance (x := p) (y := q) (o := D.point x) (by rw [t₀,hu]) (by rw [t₁,t₀])
  have qz := third_distance (x := q) (y := z) (o := D.point x) (by rw [t₁,norm_mul,hu,unit,mul_one])
    (by rw [t₂,t₁,sq,mul_assoc])
  have zp := third_distance (x := z) (y := p) (o := D.point x)
    (by rw [t₂,norm_mul,norm_pow,unit,hu,one_pow,mul_one])
    (by rw [t₂,t₀,← mul_assoc,← pow_succ', (Conjugates.step_primitive (n := 3) (by decide)).pow_eq_one,
      one_mul])
  exact (not_le_of_gt (area_limit eq)) (equilateral_width hz hp hq qz
    ((Hex.dist_comm ..).trans pq) ((Hex.dist_comm ..).trans zp))

end
end PolygonDissection.Research.RowGraph.SquareHex
