import PolygonDissection.Research.RowGraph.DoubleSide
import PolygonDissection.Research.RowGraph.Bends
import PolygonDissection.Research.RowGraph.Inward

/-! # Displaced pairs of sides

The second side is read locally. A short ray toward any point
of the line parallel to it through the centre enters its owner.
In the triangle this line crosses both arms at known coordinates.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement ProblemNormalization RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}
theorem adjacent_of_unit {l : Fin 6} (h : sqDist (V l) (V j) = 1) :
    trueEdge hexagon (V j) (V l) := by
  rcases choices j l with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [sqDist] at h
  · exact full_six _
  · exact RegularHull.reverse (full_six _)
  · linarith [long j]
  · rw [dist_comm] at h
    linarith [long l]
  linarith [diam j]

theorem vector_sum (u : dot x x = 1) (v : dot y y = 1) (w : dot z z = 1)
    (h : sqDist y x = 1) (k : sqDist z y = 1) (e : sqDist z x = 3) : x+z = y := by
  apply ProblemNormalization.eq_of_sqDist_eq_zero
  simp only [dot,sqDist,Prod.fst_add,Prod.snd_add] at *
  linear_combination h+k-e-v+u+w

/-- The hexagon centre, placed back in the triangle, is the unit
point on the other arm. -/
theorem placed_center {g : RigidMotion} (a : ℝ)
    (eq : g.toEquiv x + g.toEquiv (bend a x y z) = g.toEquiv (arm a x y)) :
    g.toEquiv (arm a x z) = 0 := by
  have e : arm a x z = (bend a x y z -ᵥ arm a x y) +ᵥ x := by
    ext <;> simp [arm,bend,mix] <;> ring
  rw [e,← coe_asAffine,AffineMap.map_vadd,AffineMap.linearMap_vsub,coe_asAffine,← eq]
  change _ - (_ + _) + _ = (0:Plane)
  abel

/-- Two actual edges, together with approaches to the interior
at the second edge. -/
def Arrow (a : ℝ) (R : Set Plane) (t u v : Fin 3) :=
  trueEdge R (T a t) (arm a (T a t) (T a u)) ∧
  let b := arm a (T a t) (T a u)
  let c := bend a (T a t) (T a u) (T a v)
  trueEdge R b c ∧
    ∀ p ∈ openSegment ℝ b c, ∀ r : ℝ,
      Enters R p (arm a (T a t) (T a v) + r • (c-b))

include D pos eq three

theorem to_arrow {l : Fin 6} (im : (f k).toEquiv (T a t) = V i) (h : Hook (Q k) i j l) :
    ∃ u v : Fin 3, t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ Arrow a (P k) t u v ∧
      (f k).toEquiv (arm a (T a t) (T a u)) = V j ∧
      (f k).toEquiv (bend a (T a t) (T a u) (T a v)) = V l := by
  obtain ⟨p,hp⟩ := (f k).toEquiv.surjective (V j)
  obtain ⟨q,hq⟩ := (f k).toEquiv.surjective (V l)
  obtain ⟨ab,bc,e,g,d⟩ := h
  have back := adjacent_of_unit g
  have center := vector_sum (unit i) (unit j) (unit l) e g d
  rw [← D.move,← im,← hp,trueEdge_image_iff] at ab
  rw [← D.move,← hp,← hq,trueEdge_image_iff] at bc
  rw [← im,← hp,(f k).preserves] at e
  rw [← hp,← hq,(f k).preserves] at g
  rw [← im,← hq,(f k).preserves] at d
  obtain ⟨u,n,r⟩ := on_arm D pos eq three ab
  have third : ∀ x y : Fin 3, ∃ v, x ≠ v ∧ y ≠ v := by decide
  obtain ⟨v,m,o⟩ := third t u
  have mem := D.left.piece_subset k (ends (D.left.pieces k) bc).2
  obtain ⟨rfl,rfl⟩ := bend_unique pos n m o r mem e g d
  refine ⟨u,v,n,m,o,⟨ab,bc,?_⟩,hp,hq⟩
  intro w hw r
  apply D.right.enters_image D.s (f k) (D.move k) _ _ hw _ r
  · rw [← D.move,trueEdge_image_iff]
    exact bc
  · rw [hp,hq]
    exact back.2.2.2.1
  rw [placed_center (y := T a u) _ (by rw [im,hq,hp,center])]
  exact center_inside 0 one_ne_zero (by decide : 3 ≤ 6)

end
end PolygonDissection.Research.RowGraph.Hex
