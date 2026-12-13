import PolygonDissection.Research.RowGraph.Convexity
import PolygonDissection.Research.RowGraph.FromDissection

/-! # Dissection bounds from intrinsic turns -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G)
include p q

/-- The vertex bound for equiangular polygons. Neither constant
side lengths nor convexity are part of the hypotheses. -/
theorem Equiangular.bound (a : Equiangular H m) (b : Equiangular G n)
    (d : CommonDissection SimplePolygon H G k) :
    m + n + 4 ≤ 4 * k + 2 * max (m.gcd n) (m.gcd 2 + n.gcd 2) := by
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection p q (a.convex p) (b.convex q) d
  have h := D.vertex_bound a b
  rw [Fintype.card_fin] at h
  omega

/-- The original general bound from intrinsic data, including arbitrary
scales and placements. Convexity follows from the measured turns. -/
theorem Regular.bound (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
    (d : CommonDissection SimplePolygon H G k) : m+n+6 ≤ 4*k + W m n :=
  regular_polygon_bound p q (a.toEquiangular.convex p) (b.toEquiangular.convex q) a b ne d

end
end PolygonDissection.Research.RowGraph
