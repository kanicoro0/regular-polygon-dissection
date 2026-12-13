import PolygonDissection.Research.RowGraph.ConnectedHex
import PolygonDissection.Research.RowGraph.ChordAngles

/-! # No three simple polygon pieces for a square and a hexagon -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement Aligned Conjugates EndpointGeometry
open scoped Classical Real ComplexConjugate
noncomputable section

namespace RegularHull
variable {m : ℕ} {L : ℝ}

theorem unit_rational (h : 3 ≤ m) (c : ℂ) : RationalSides (polygon c 1 m) := by
  intro x y edge
  obtain ⟨i,rfl⟩ := listed c one_ne_zero h edge.2.1
  obtain ⟨j,rfl⟩ := listed c one_ne_zero h edge.2.2.1
  have t := direction_power c 1 i j edge.1
  rw [map_one,one_pow,mul_one] at t
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2*m*2,by omega,?_⟩
  rw [pow_mul,pow_mul,t,← pow_mul,mul_comm m 2,pow_mul,neg_sq,one_pow,one_pow]

end RegularHull

open RegularHull

namespace SquareHex
variable {a : ℝ} {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}

theorem square_impossible (D : Diagram (square a) hexagon P Q f) (pos : 0 < a)
    (eq : 2*a^2 = 3*Real.sqrt 3) (three : Fintype.card K = 3) : False := by
  have A := (square_regular pos).2.2
  have B := hexagon_regular.2.2
  have right : RationalSides hexagon := unit_rational (by decide) _
  obtain ⟨out,vis,mix,odd,s,t,hit⟩ := witnesses D pos eq three
  exact D.direction_obstruction A B (square_rational pos) right out three vis mix odd
    (D.port_kind pos s false) (D.port_kind pos t false)
    (D.port_fixed pos s false) (D.port_fixed pos t false) hit

end SquareHex

theorem no_square_hexagon {H G : Set Plane} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)
    (a : Regular H 4 L) (b : Regular G 6 M) :
    ¬CommonDissection SimplePolygon H G 3 := by
  intro d
  obtain ⟨x,pos,eq,m⟩ := square_hexagon p q u v a b d
  obtain ⟨t,c,_⟩ := square_regular pos
  obtain ⟨s,r,_⟩ := hexagon_regular
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection t s c r m
  exact SquareHex.square_impossible D pos eq (Fintype.card_fin _)

end
end PolygonDissection.Research.RowGraph
