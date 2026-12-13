import PolygonDissection.Research.RowGraph.TriangleSquare
import PolygonDissection.Research.Filling.Coarsen

/-! # Triangle and square at the six public theorem types

The simple-polygon proof works at the two given scales directly.
For connected interiors we use the same coarsening argument as for
all regular polygons. No corner assignment is needed for the reduction.
-/
namespace PolygonDissection.Research.TriangleSquare
open ProblemStatement RowGraph

variable {a s : ℝ} {T S : Set Plane}

namespace Simple

theorem normalized : simpleGoal := by
  rintro ⟨k,h,d⟩
  have := triangle_square (by unfold unitAreaSide; positivity) one_pos d
  omega

/-- The two reference scales and placements can be chosen independently. -/
theorem placed (p : 0 < a) (q : 0 < s) (r : RigidImage (triangle a) T)
    (w : RigidImage (square s) S) : ¬ AtMostThree SimplePolygon T S := by
  rintro ⟨k,h,d⟩
  have := triangle_square p q (RegularHull.replace_hosts r w d)
  omega

theorem arbitraryScale : generalSimpleGoal :=
  fun _ _ p q _ _ _ r w => placed p q r w

theorem equalArea : ProblemArea.measureGeneralGoal SimplePolygon :=
  fun _ _ p q _ _ r w _ => placed p q r w

end Simple

namespace InteriorConnected

theorem normalized : NormalizedGoal InteriorConnectedPolygon :=
  fun h => Simple.normalized (Filling.reduce (RegularHull.triangle_regular
    (by unfold unitAreaSide; positivity)).1 (RegularHull.square_regular one_pos).1 h)

theorem placed (p : 0 < a) (q : 0 < s) (r : RigidImage (triangle a) T)
    (w : RigidImage (square s) S) : ¬ AtMostThree InteriorConnectedPolygon T S := by
  intro d
  have simple {P Q} (t : SimplePolygon P) (v : RigidImage P Q) : SimplePolygon Q := by
    obtain ⟨f,rfl⟩ := v
    exact ProblemNormalization.simplePolygon_image f.toEquiv 1 one_ne_zero
      (fun x y => by rw [one_mul,f.preserves]) t
  exact Simple.placed p q r w
    (Filling.reduce (simple (RegularHull.triangle_regular p).1 r)
      (simple (RegularHull.square_regular q).1 w) d)

theorem arbitraryScale : interiorConnectedGoal :=
  fun _ _ p q _ _ _ r w => placed p q r w

theorem equalArea : ProblemArea.measureGeneralGoal InteriorConnectedPolygon :=
  fun _ _ p q _ _ r w _ => placed p q r w

end InteriorConnected
end PolygonDissection.Research.TriangleSquare
