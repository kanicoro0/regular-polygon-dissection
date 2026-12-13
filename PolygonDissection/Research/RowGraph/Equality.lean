import PolygonDissection.Research.RowGraph.JointShare
import PolygonDissection.Research.RowGraph.FromDissection

/-! # Physical equality conditions for common dissections

If the sum of the two individual weights is strictly greater than
the common divisor, equality forces both graphs to separate and
the exterior can change owner at only a bounded number of points.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

variable {L M : ℝ} {m n : ℕ} (a : Regular H m L) (b : Regular G n M)
variable (ne : m ≠ n)
variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)

include a b ne win eq

theorem equality :
    D.separate ∧ (D.wiring a.pos).Separated ∧ (∃! C, D.gap m n C = 2) ∧
      2 * (D.joints false).card + A m ≤ m ∧ 2 * (D.joints true).card + A n ≤ n := by
  have h := a.toEquiangular
  have g := b.toEquiangular
  have o := D.wiring_ordered a.toEquilateral b.toEquilateral
  have irr := D.scale_irrational a b ne
  have vis := D.visible_of_regular a b ne
  have v := D.separate_vertices a.pos h g o irr win eq vis
  have r := D.separate_rows a.pos h g o irr win eq vis
  exact ⟨v,r,D.single_gap h g win eq v,D.joint_bound a.pos h g win eq v r false,
    D.joint_bound a.pos h g win eq v r true⟩

include D in
theorem exterior_contacts :
    {z | Joint H P z}.Finite ∧ {z | Joint G Q z}.Finite ∧
      2 * {z | Joint H P z}.ncard + A m ≤ m ∧ 2 * {z | Joint G Q z}.ncard + A n ≤ n := by
  obtain ⟨_,_,_,l,r⟩ := D.equality a b ne win eq
  have left : {z | Joint H P z}.ncard = (D.joints false).card := D.contact_count false
  have right : {z | Joint G Q z}.ncard = (D.joints true).card := D.contact_count true
  rw [left,right]
  exact ⟨D.contact_finite false,D.contact_finite true,l,r⟩

end
end PolygonDissection.Research.RowGraph.Diagram

namespace PolygonDissection.Research.RowGraph
open ProblemStatement

/-- The number counts distinct points shared by two or more of the
given closed pieces on the original frontier, including split corners. -/
theorem regular_tiling_contacts {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} {m n : ℕ} {L M : ℝ} (B : Tiling H P) (C : Tiling G Q)
    (hf : ∀ i, (f i).toEquiv '' P i = Q i) (a : Regular H m L) (b : Regular G n M)
    (ne : m ≠ n) (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n) :
    {z | Joint H P z}.Finite ∧ {z | Joint G Q z}.Finite ∧
      2 * {z | Joint H P z}.ncard + A m ≤ m ∧ 2 * {z | Joint G Q z}.ncard + A n ≤ n := by
  obtain ⟨D⟩ := Diagram.of_tilings B C hf
  exact D.exterior_contacts a b ne win eq

end PolygonDissection.Research.RowGraph
