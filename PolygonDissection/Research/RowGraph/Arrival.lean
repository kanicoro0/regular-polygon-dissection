import PolygonDissection.Research.RowGraph.Arrow

/-! # Two displaced pairs force a local collision

Both pictures use a single line parameter and the same target
point. All coordinates are affine. Only the inequalities 2 < a < 3
are needed for the collision.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement ProblemNormalization RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)

variable {k : K} {i j : Fin 6} {t : Fin 3}
open Set
variable {u v : Fin 3}

/-- From the displaced bend one can always aim at the point one unit
from the other apex. In the parallel case the two open edges share
their intersection midpoint. -/
theorem hit_base (nz : a ≠ 0) (x y z : Plane) :
    arm a z x = arm a x z + (a-2) • (bend a x y z - arm a x y) := by
  ext <;> simp [arm,bend,mix] <;> field_simp <;> ring

/-- For two arrows pointing to the same apex the two edge
parameters sum to the side length minus one. -/
theorem opposed (nz : a ≠ 0) (x y z : Plane) (r : ℝ) :
    AffineMap.lineMap (arm a x y) (bend a x y z) r =
    AffineMap.lineMap (arm a z y) (bend a z y x) (a-1-r) := by
  ext <;> simp [AffineMap.lineMap_apply_module,arm,bend,mix] <;> field_simp <;> ring

theorem arrival_eq (h : a ≠ 0) (x y z : Plane) :
    bend a z y x = AffineMap.lineMap (arm a x y) (bend a x y z) (a-2) := by
  rw [opposed h,show a-1-(a-2) = 1 by ring,AffineMap.lineMap_apply_one]

/-- The only two relative orientations give either two simultaneous
approaches to open interiors or penetration by a true edge. -/
theorem collision {P Q : Set Plane} (s : SimplePolygon Q)
    (dis : Disjoint (interior P) (interior Q))
    (lo : 2 < a) (hi : a < 3)
    (one : Arrow a P t u v)
    (two : Arrow a Q v u t ∨ Arrow a Q v t u) : False := by
  let x := T a t
  let y := T a u
  let z := T a v
  have nz : a ≠ 0 := by linarith
  have enter (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      Enters P (AffineMap.lineMap (arm a x y) (bend a x y z) r) (arm a z x) := by
    rw [hit_base nz x y z]
    apply one.2.2
    rw [openSegment_eq_image_lineMap]
    exact ⟨r,hr,rfl⟩
  rcases two with ⟨_,_,e⟩|⟨_,bc,_⟩
  · let r := (a-1)/2
    have hr : r ∈ Ioo (0:ℝ) 1 := by constructor <;> unfold r <;> linarith
    have q : Enters Q (AffineMap.lineMap (arm a z y) (bend a z y x) r) (arm a z x) := by
      have m : AffineMap.lineMap (arm a z y) (bend a z y x) r ∈
          openSegment ℝ (arm a z y) (bend a z y x) := by
        rw [openSegment_eq_image_lineMap]; exact ⟨r,hr,rfl⟩
      simpa only [zero_smul,add_zero] using e _ m 0
    have p := enter r hr
    rw [opposed nz,show a-1-r = r by unfold r; ring] at p
    exact p.separate q dis
  have p := enter (a-2) (by constructor <;> linarith)
  rw [← arrival_eq nz,bend_swap] at p
  have n := dis.closure_right isOpen_interior
  rw [Secant.simple_regular _ s] at n
  apply p.avoids n
  rw [segment_symm]
  exact bc.2.2.2.1.trans s.1.isClosed.frontier_subset

include D pos eq

theorem arrow_collision {b : K} (ne : k ≠ b)
    (a₁ : Arrow a (P k) t u v)
    (a₂ : Arrow a (P b) v u t ∨ Arrow a (P b) v t u) : False :=
  collision (D.left.pieces _) (D.left.disjoint ne) (by nlinarith) (by nlinarith) a₁ a₂

end
end PolygonDissection.Research.RowGraph.Hex
