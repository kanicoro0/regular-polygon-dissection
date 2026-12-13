import PolygonDissection.Research.RowGraph.CircularTurn
import PolygonDissection.Research.RowGraph.FromDissection

/-! # Applying the dissection bound to explicit regular polygons

The supporting-line description identifies the intrinsic sides in
both orientations. The result has no host, angle or scale hypotheses
besides the two nonzero radius vectors and the two polygon sizes.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open EndpointGeometry LeafRigidCorners LeafTrueEdges DirectedAngle

variable (c)

theorem side_true (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    trueEdge (polygon c a n) (vertex c a n i) (vertex c a n (ProblemStatement.next i)) := by
  refine ⟨(vertex_injective ha c n).ne (SimplePolygonLocal.next_ne_self h i).symm,
    corner c ha h i,corner c ha h _,side c ha h i,?_⟩
  intro p hp hc
  obtain ⟨j,rfl⟩ := listed c ha h hc
  exact (vertex_on_wall ha h (edge_wall ha h i hp).2).imp
    (congrArg (vertex c a n)) (congrArg (vertex c a n))

theorem reverse {H : Set Plane} {p q : Plane} (e : trueEdge H p q) : trueEdge H q p := by
  refine ⟨e.1.symm,e.2.2.1,e.2.1,?_,?_⟩
  · rw [segment_symm]
    exact e.2.2.2.1
  rw [segment_symm]
  exact fun x hx h => (e.2.2.2.2 x hx h).symm

theorem adjacent (ha : a ≠ 0) (h : 3 ≤ n) (p q : Plane) :
    trueEdge (polygon c a n) p q ↔
      ∃ i : Fin n, (p = vertex c a n i ∧ q = vertex c a n (ProblemStatement.next i)) ∨
        (q = vertex c a n i ∧ p = vertex c a n (ProblemStatement.next i)) := by
  constructor
  · intro e
    obtain ⟨j,rfl⟩ := listed c ha h e.2.1
    obtain ⟨k,rfl⟩ := listed c ha h e.2.2.1
    obtain ⟨_,i,on⟩ := (frontier_iff ha h _).mp (e.2.2.2.1
      ⟨(1:ℝ)/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩)
    obtain ⟨v,w⟩ := both_on_wall ha h i (vertex_mem c a j) (vertex_mem c a k)
      (by norm_num : 0 < (1:ℝ)/2) (by norm_num : 0 < (1:ℝ)/2) (by norm_num) on
    refine ⟨i,?_⟩
    rcases vertex_on_wall ha h v with rfl|rfl <;>
      rcases vertex_on_wall ha h w with rfl|rfl
    · exact (e.1 rfl).elim
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    exact (e.1 rfl).elim
  rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact side_true c ha h i
  exact reverse (side_true c ha h i)

theorem neighbors (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) {p : Plane}
    (e : trueEdge (polygon c a n) (vertex c a n (ProblemStatement.next i)) p) :
    p = vertex c a n i ∨
    p = vertex c a n (ProblemStatement.next (ProblemStatement.next i)) := by
  obtain ⟨j,⟨e,eq⟩|⟨eq,e⟩⟩ := (adjacent c ha h _ _).mp e
  · have : ProblemStatement.next i = j := vertex_injective ha c n e
    exact .inr (by rw [eq,this])
  have eq' : i = j := (finRotate n).injective (by
    rw [SimplePolygonLocal.rotate_eq_next,SimplePolygonLocal.rotate_eq_next]
    exact vertex_injective ha c n e)
  exact .inl (by rw [eq,eq'])

theorem regular (ha : a ≠ 0) (h : 3 ≤ n) :
    Regular (polygon c a n) n (sideLength a n) where
  size := h
  count := count c ha h
  atCorner p q r e f ne := by
    obtain ⟨j,rfl⟩ := listed c ha h e.2.1
    obtain ⟨i,eq⟩ := (finRotate n).surjective j
    rw [SimplePolygonLocal.rotate_eq_next] at eq
    subst j
    rcases neighbors c ha h i e with rfl|rfl <;>
      rcases neighbors c ha h i (reverse f) with rfl|rfl
    · exact (ne rfl).elim
    · rw [back]
      change |turn _ (chord c a (ProblemStatement.next i)) - π| = _
      rw [turn_prev c ha h,add_sub_cancel_left,
        abs_of_pos (step_range h).1]
    · rw [back]
      change |turn (chord c a (ProblemStatement.next i)) _ - π| = _
      rw [turn_next c ha h,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (step_range h).1]
    exact (ne rfl).elim
  pos := side_pos ha h
  length p q e := by
    rw [← vector_size]
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adjacent c ha h p q).mp e
    · exact chord_norm_eq c a i
    rw [back,norm_neg,chord_norm_eq]

theorem dissection_bound {m k : ℕ} {b : ℂ} (d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    (dis : CommonDissection SimplePolygon (polygon c a m) (polygon d b n) k) :
    m+n+6 ≤ 4*k + W m n :=
  regular_polygon_bound (simple c ha hm) (simple d hb hn) (convex ..) (convex ..)
    (regular c ha hm) (regular d hb hn) ne dis

end
end PolygonDissection.Research.RowGraph.RegularHull
