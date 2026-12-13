import PolygonDissection.Research.RowGraph.SixSides
import PolygonDissection.Research.RowGraph.LinkedBudget
import PolygonDissection.Research.RowGraph.HexFan
import PolygonDissection.Research.RowGraph.StandardDirections

/-! # The connected case produces both orientation witnesses -/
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

include pos eq three

theorem witnesses :
    1/a ∉ Conjugates.turnField ∧
    (∀ j, ((N).part j).Meets false ∨ ((N).part j).Meets true) ∧
    (∃ j, ((N).part j).Both) ∧ 0 < (N).oddCycles ∧
    ∃ s t, (N).move (D.rightPort s false) = D.rightPort t false := by
  have A := (square_regular pos).2.2
  have B := hexagon_regular.2.2
  obtain ⟨sep,vis,irr⟩ := D.fifth_separates A B (.inr rfl)
  have o := D.wiring_ordered A.toEquilateral B.toEquilateral
  have hs := (N).bounds_part o irr
  have mix := separated_impossible D pos eq three
  obtain ⟨trees,out,odd,j,k,diff,both,pure,u,v,rest⟩ :=
    D.linked_shape A.toEquiangular B.toEquiangular three pos vis hs mix
  have six : Fintype.card (Side D.s) = 6 := by
    rw [← Nat.card_eq_fintype_card,D.right.side_count,← D.right_count,D.right_size B.toEquiangular]
  exact ⟨sep,out,⟨j,both⟩,odd,D.six_same_start pos six trees o hs diff pure u v rest⟩

end
end PolygonDissection.Research.RowGraph.SquareHex
