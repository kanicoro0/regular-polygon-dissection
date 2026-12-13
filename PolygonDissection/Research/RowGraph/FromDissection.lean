import PolygonDissection.Research.RowGraph.Scale
import PolygonDissection.Research.RowGraph.TreeProjection
import PolygonDissection.ProblemNormalizationTransport

/-! # The general regular polygon bound for common dissections

The input on pieces in the last theorem is exactly
`ProblemStatement.CommonDissection ProblemStatement.SimplePolygon`.
All subdivision, graph, area and number-theoretic hypotheses have
been discharged for this class. The hosts need no normalization.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement
open scoped Classical
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}

namespace Diagram

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram H G P Q f) (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
include D a b ne

theorem separated :
    ∃ A : Subfield ℝ, 2 / (m:ℝ) ∈ Aligned.allowed A ∧ 2 / (n:ℝ) ∈ Aligned.allowed A ∧
      M / L ∉ A :=
  Conjugates.separation a.size b.size ne a.pos b.pos (D.area_eq a b)

theorem scale_irrational : Irrational (M / L) := by
  obtain ⟨A,_,_,out⟩ := D.separated a b ne
  rintro ⟨q,h⟩
  exact out (h ▸ SubfieldClass.ratCast_mem A q)

theorem visible_of_regular : D.Visible := by
  obtain ⟨_,ha,hb,out⟩ := D.separated a b ne
  exact D.visible_of_separation a b ha hb out

theorem bound : (m : ℤ) + n + 6 - W m n ≤ 4 * Fintype.card K :=
  D.regular_bound a b (D.scale_irrational a b ne) (D.visible_of_regular a b ne)

end Diagram

/-- Two explicit tilings with a specified motion for each piece. -/
theorem regular_tiling_bound {K : Type*} [Fintype K] {P Q : K → Set Plane}
    (B : Tiling H P) (C : Tiling G Q) (f : K → RigidMotion)
    (hf : ∀ i, (f i).toEquiv '' P i = Q i) (a : Regular H m L) (b : Regular G n M)
    (ne : m ≠ n) : m + n + 6 ≤ 4 * Fintype.card K + W m n := by
  obtain ⟨D⟩ := Diagram.of_tilings B C hf
  have := D.bound a b ne
  omega

/-- Extract a single diagram from PD's statement of a dissection. -/
theorem diagram_of_dissection (p : SimplePolygon H) (q : SimplePolygon G)
    (u : Convex ℝ H) (v : Convex ℝ G) (d : CommonDissection SimplePolygon H G k) :
    ∃ (P Q : Fin k → Set Plane) (f : Fin k → RigidMotion), Nonempty (Diagram H G P Q f) := by
  obtain ⟨P,f,hp,cp,cq,dp,dq⟩ := d
  let Q := fun i => (f i).toEquiv '' P i
  have hq (i) : SimplePolygon (Q i) := by
    apply ProblemNormalization.simplePolygon_image (f i).toEquiv 1 one_ne_zero _ (hp i)
    intro x y
    rw [one_mul]
    exact (f i).preserves x y
  exact ⟨P,Q,f,Diagram.of_tilings ⟨p,u,hp,cp,dp⟩ ⟨q,v,hq,cq,dq⟩ (fun _ => rfl)⟩

/-- Unequal side counts, arbitrary positive scales and positions,
possibly nonconvex simple pieces, with reflections allowed. -/
theorem regular_polygon_bound (p : SimplePolygon H) (q : SimplePolygon G)
    (u : Convex ℝ H) (v : Convex ℝ G) (a : Regular H m L) (b : Regular G n M)
    (ne : m ≠ n) (d : CommonDissection SimplePolygon H G k) :
    m + n + 6 ≤ 4 * k + W m n := by
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection p q u v d
  have h := D.bound a b ne
  rw [Fintype.card_fin] at h
  omega

end
end PolygonDissection.Research.RowGraph
