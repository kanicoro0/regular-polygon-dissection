import PolygonDissection.Research.RowGraph.SeparatedHex
import PolygonDissection.Research.RowGraph.WholeRow

/-! # Full-edge propagation to the branches of a separated tree -/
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

include pos eq three sep
theorem unmarked_length {B : D.Cluster} (tree : D.disk B) (r : D.r B = 0)
    (d) (h : D.cluster (D.vertex d) = B) : D.slotLength d = 1 := by
  obtain ⟨C,mix⟩ := must_mix D pos eq three sep
  apply D.constant_length tree _ d h
  intro i b e
  let c := (N).cut.cls (i,b)
  have tag : D.tag pos c = B := e
  have only : ¬ ((N).part ((N).block i)).Meets false := fun meet =>
    Nat.ne_of_gt ((D.tree_shore pos sep tree tag false).mp meet) r
  have clean (j) (p : (N).block j = (N).block i) (m : (N).mark j) : False :=
    only (p ▸ marks_reach_square D pos eq three sep mix m)
  obtain ⟨gap,_,len⟩ := (N).unmarked
    (D.wiring_ordered (square_regular pos).2.2.toEquilateral hexagon_regular.2.2.toEquilateral) clean
  have fixed : (N).join (i,true) = (i,true) := ((N).join_eq _).mpr gap
  have hi : (N).kind i = true := by
    cases h : (N).kind i
    · exact (only (((N).meets_iff _ _).mpr ⟨_,rfl,fixed,h⟩)).elim
    rfl
  rw [hi,if_pos rfl,abs_of_pos (div_pos one_pos pos),D.wire_track,D.read_length pos] at len
  exact (div_left_inj' pos.ne').mp len

end
end PolygonDissection.Research.RowGraph.SquareHex
