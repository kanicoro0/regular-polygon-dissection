import PolygonDissection.Research.RowGraph.IntrinsicBound
import PolygonDissection.Research.RowGraph.Intrinsic
import PolygonDissection.Research.RowGraph.Candidates
import PolygonDissection.Research.RowGraph.TriangleHexagon
import PolygonDissection.Research.RowGraph.SquareHexagon
import PolygonDissection.Research.RowGraph.TriangleSquare

/-! # No three-piece dissection between regular polygons of different side counts

The bound and the minimum number of boundary changes leave three pairs. Each of the three arguments
uses the same dissection model, endpoint paths and geometric estimates.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement RegularHull
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)
include p q u v

theorem triangle_square_bound (a : Regular H 3 L) (b : Regular G 4 M)
    (d : CommonDissection SimplePolygon H G k) : 4 ≤ k := by
  have e := replace_hosts (standard_image p u a) (standard_image q v b) d
  rw [standard_three,standard_four b.pos.le] at e
  exact triangle_square a.pos b.pos e

theorem hexagon_candidates (a : Regular H m L) (b : Regular G n M)
    (lt : m < n) (hk : k ≤ 3) (d : CommonDissection SimplePolygon H G k) :
    k = 3 ∧ (m = 3 ∨ m = 4) ∧ n = 6 := by
  obtain ⟨e,h|h|h⟩ := regular_polygon_candidates p q u v a b lt hk d
  · obtain ⟨rfl,rfl⟩ := h
    exact (not_lt_of_ge (triangle_square_bound p q u v a b d) (by omega)).elim
  · exact ⟨e,.inl h.1,h.2⟩
  exact ⟨e,.inr h.1,h.2⟩

private theorem four_of_lt (a : Regular H m L) (b : Regular G n M) (lt : m < n)
    (d : CommonDissection SimplePolygon H G k) : 4 ≤ k := by
  by_contra! h
  obtain ⟨rfl,t,rfl⟩ := hexagon_candidates p q u v a b lt (by omega) d
  rcases t with rfl|rfl
  · exact no_triangle_hexagon p q u v a b d
  exact no_square_hexagon p q u v a b d

omit u v

/-- Different side counts require at least four simple polygon pieces.
The areas, scales and relative placement are unconstrained. Reflections
are allowed independently for each piece. There are no independent
convexity, angle-grid or equal-area assumptions. -/
theorem regular_polygon_four (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
    (d : CommonDissection SimplePolygon H G k) : 4 ≤ k := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact four_of_lt p q (a.convex p) (b.convex q) a b lt d
  exact four_of_lt q p (b.convex q) (a.convex p) b a gt (swap_hosts d)

theorem no_three_regular (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n) :
    ¬ AtMostThree SimplePolygon H G := by
  rintro ⟨k,hk,d⟩
  exact (not_lt_of_ge (regular_polygon_four p q a b ne d)) (by omega)

omit p q in
/-- Explicit regular polygons specified by nonzero radius vectors. -/
theorem RegularHull.no_three {c d x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n) :
    ¬ AtMostThree SimplePolygon (polygon c x m) (polygon d y n) :=
  no_three_regular (simple c hx hm) (simple d hy hn)
    (regular c hx hm) (regular d hy hn) ne

theorem regular_congruent (a : Regular H m L) (b : Regular G m L) : RigidImage H G := by
  obtain ⟨f,rfl⟩ := standard_image p (a.convex p) a
  obtain ⟨g,rfl⟩ := standard_image q (b.convex q) b
  let r := LeafRigidCorners.inverseMotion f
  let h : RigidMotion := ⟨r.toEquiv.trans g.toEquiv,by
    intro x y
    rw [Equiv.trans_apply,Equiv.trans_apply,g.preserves,r.preserves]⟩
  refine ⟨h,?_⟩
  change (g.toEquiv ∘ f.toEquiv.symm) '' (f.toEquiv '' standard m L) = _
  rw [Set.image_comp,Equiv.symm_image_image]

/-- If the side counts have not been specified to be different, a
witness with at most three pieces forces congruence of the two hosts. -/
theorem small_regular_congruent (a : Regular H m L) (b : Regular G n M)
    (d : AtMostThree SimplePolygon H G) : m = n ∧ L = M ∧ RigidImage H G := by
  have e : m = n := Classical.byContradiction fun h => no_three_regular p q a b h d
  subst n
  obtain ⟨k,_,d⟩ := d
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection p q (a.convex p) (b.convex q) d
  have eq := D.area_eq a b
  have nz : 0 < (m:ℝ) * Aligned.slope (Aligned.step m) := by
    have := Aligned.slope_pos a.size
    have := a.size
    positivity
  have same := mul_left_cancel₀ nz.ne' eq
  have t : L = M := by nlinarith only [same,a.pos,b.pos]
  subst M
  exact ⟨rfl,rfl,regular_congruent p q a b⟩

end
end PolygonDissection.Research.RowGraph
