import PolygonDissection.Research.RowGraph.TriangleCone
import PolygonDissection.Research.RowGraph.ClosedCorners

/-! # Both edges at the apex are accounted for

The two boundary arms are distinct. Thus an edge with its
starting point at a triangular apex must be one of them.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}

open LeafRealAngleFiber CommonEdgeOwners LeafRawPlacement

theorem scaled_diff (p q : Plane) (r s : ℝ) (h : r+s = 1) :
    diff (r • p + s • q) p = s • diff q p := by
  rw [show r = 1-s by linarith]
  ext <;> simp [diff] <;> ring

theorem different_arms (m : x ∈ segment ℝ (T a t) (T a (t+1)))
    (n : y ∈ segment ℝ (T a t) (T a (t+2))) (h : T a t ≠ x) : x ≠ y := by
  have zero : slack (T a t) x y = 0 := by
    obtain ⟨r,s,_,_,e,rfl⟩ := m
    obtain ⟨u,v,_,_,f,rfl⟩ := n
    rw [exact_slack a t (r := s) (s := 0) (t := 0) (u := v)]
    · ring
    · rw [scaled_diff _ _ _ _ e]; ext <;> simp [combo]
    rw [scaled_diff _ _ _ _ f]; ext <;> simp [combo]
  rintro rfl
  have q : 0 < sqDist x (T a t) := lt_of_le_of_ne (by unfold sqDist; positivity)
    (fun e => h (ProblemNormalization.eq_of_sqDist_eq_zero e.symm).symm)
  rw [slack,← sq_dot] at zero
  nlinarith [sq_pos_of_pos q]

theorem two_only {H : Set Plane} (w : Raw (withExterior H P)) {o : Plane}
    (u : trueEdge (P k) o x) (v : trueEdge (P k) o y) (n : x ≠ y)
    (g : trueEdge (P k) o z) : z = x ∨ z = y := by
  let d := raw w.data w.cornerEquivalence
    (⟨(k,o),u.2.1⟩ : RealCorner (Q := withExterior H P))
  have e := raw_coordinates _ _ w.corner_coordinates
    (⟨(k,o),u.2.1⟩ : RealCorner (Q := withExterior H P))
  have m {p} (r : trueEdge (P k) o p) :
      p = w.edges.q d ∨ p = w.edges.p ((LeafTruePermutation.truePerm w.data).symm d) :=
    Tiling.adjacent_edge w (i := k) (d := d) e.1
      (by rw [show w.edges.p d = o from e.2]; exact r)
  have f {b c x y z : Plane} (n : x ≠ y) (r : x = b ∨ x = c)
      (s : y = b ∨ y = c) (v : z = b ∨ z = c) : z = x ∨ z = y := by
    rcases r with rfl|rfl <;> rcases s with rfl|rfl <;>
      first | exact (n rfl).elim | exact v | exact v.symm
  exact f n (m u) (m v) (m g)

include D pos eq three

theorem has_arm (ap : T a t ∈ P k) {u} (n : t ≠ u) :
    ∃ p, p ∈ segment ℝ (T a t) (T a u) ∧ trueEdge (P k) (T a t) p := by
  obtain ⟨j,_,p,_,m,e,_⟩ := D.left.arms D.t (triangle_regular pos).2.2 three
    (small D eq) D.count₁ (between_corners pos n)
  have hx := (D.left.pieces j).1.isClosed.frontier_subset e.2.1.1
  have c := (triangle_corners pos _).mpr ⟨t,rfl⟩
  obtain rfl := D.left.unsplit D.t (triangle_regular pos).2.2 three (small D eq) c ap hx
  exact ⟨p,m,e⟩

theorem on_arm (e : trueEdge (P k) (T a t) z) :
    ∃ u : Fin 3, t ≠ u ∧ z ∈ segment ℝ (T a t) (T a u) := by
  have ap := (D.left.pieces k).1.isClosed.frontier_subset e.2.1.1
  have m : t ≠ t+1 := by fin_cases t <;> decide
  have n : t ≠ t+2 := by fin_cases t <;> decide
  obtain ⟨p,x,g⟩ := has_arm D pos eq three ap m
  obtain ⟨q,y,h⟩ := has_arm D pos eq three ap n
  rcases two_only D.t g h (different_arms x y g.1) e with rfl|rfl
  · exact ⟨_,m,x⟩
  exact ⟨_,n,y⟩

end
end PolygonDissection.Research.RowGraph.Hex
