import PolygonDissection.Research.RowGraph.ChordAngles
import PolygonDissection.Research.RowGraph.Exceptional
import PolygonDissection.Research.RowGraph.SideChain
import PolygonDissection.Research.RowGraph.FromDissection
import PolygonDissection.Research.RowGraph.RationalTurns
import PolygonDissection.Research.RowGraph.Circumcircle

/-! # A piece must have a new vertex

Read the two true edges of an actual angular incidence without
discarding its owner. If all the vertices are original corners of
one of the hosts then the angular readout is on its angle grid.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafTruePermutation LeafTrueRuns LeafTrueEdges LeafRigidCorners
open LeafRealAngleFiber EndpointGeometry RegularHull
open scoped Real

variable {m n : ℕ} {L M : ℝ} {i : K}

theorem right_angle (e : D.E) : ∃ x y z, trueEdge (Q (D.owner e)) x y ∧
    trueEdge (Q (D.owner e)) x z ∧
    D.angle e = DirectedAngle.turn (vector x y) (vector x z) / π := by
  let a := raw D.s.data D.s.cornerEquivalence (D.rightCorner e)
  obtain ⟨b,hb⟩ := (truePerm D.s.data).surjective a
  have o : D.s.edges.owner (truePerm D.s.data b) = some (D.owner e) := by
    rw [hb]
    exact (raw_coordinates _ _ D.s.corner_coordinates (D.rightCorner e)).1
  have ob : D.s.edges.owner b = some (D.owner e) := (nextTrue_owner _ _).symm.trans o
  refine ⟨_,_,_,Tiling.actual_step D.s o,RegularHull.reverse (Tiling.actual_step D.s ob),?_⟩
  rw [D.angle_right]
  change LeafAngleSupply.rawAngle D.s.data a.val / π = _
  rw [← hb,chord_angle]
  rfl

theorem inscribed_angle (b : Regular G n M) (e : D.E)
    (old : ∀ p, trueCorner (Q (D.owner e)) p → trueCorner G p) :
    ∃ z : ℤ, (n:ℝ) * D.angle e = z := by
  obtain ⟨p,q,r,f,g,h⟩ := D.right_angle e
  have x := old p f.2.1
  have y := old q f.2.2.1
  have z := old r g.2.2.1
  obtain ⟨c,a,nz,_,k⟩ := (characterization b.size).mp ⟨D.right.host,D.right.convex,b⟩
  rw [k] at x y z
  obtain ⟨i,rfl⟩ := listed _ nz b.size x
  obtain ⟨j,rfl⟩ := listed _ nz b.size y
  obtain ⟨l,rfl⟩ := listed _ nz b.size z
  rw [h]
  exact inscribed nz i j l f.1 g.1

open Aligned Conjugates

/-- Each of these owners has a true corner not among the vertices of G.
The points on different pieces need not be different. -/
def freshOwners (G : Set Plane) (Q : K → Set Plane) : Finset K :=
  univ.filter fun i => ∃ p, trueCorner (Q i) p ∧ ¬ trueCorner G p

include D in
theorem three_with_new_corner {A : Subfield ℝ} (a : Regular H m L) (b : Regular G n M)
    (ha : 2 / (m:ℝ) ∈ allowed A) (hb : 2 / (n:ℝ) ∈ allowed A)
    (out : M/L ∉ A) (step : 1/(n:ℝ) ∈ allowed A) :
    3 ≤ (freshOwners G Q).card := by
  apply (D.three_exceptional a b ha hb out).trans
  apply card_le_card
  intro i hi
  obtain ⟨e,he,bad⟩ := (D.mem_exceptional _).mp hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! old
  obtain ⟨z,eq⟩ := D.inscribed_angle b e (he.symm ▸ old)
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := b.size; omega)
  apply bad
  convert (allowed A).zsmul_mem step z using 1
  rw [zsmul_eq_mul,← eq]
  field_simp

include D in
/-- At n = 6 the half-step requires only a quarter-turn and
the given exterior turn, even for the exceptional pair (3,6). -/
theorem hexagon_fresh (a : Regular H m L) (b : Regular G 6 M) (ne : m ≠ 6) :
    3 ≤ (freshOwners G Q).card := by
  obtain ⟨A,ha,hb,out⟩ := D.separated a b ne
  apply D.three_with_new_corner a b ha hb out
  convert (allowed A).sub_mem (quarter_turn A) hb using 1
  norm_num

include D in
theorem fresh_except_twelve (a : Regular H m L) (b : Regular G n M) (lt : m < n)
    (v : ¬ (m = 4 ∧ n = 12)) :
    3 ≤ (freshOwners G Q).card := by
  by_cases u : m = 3 ∧ n = 6
  · rcases u with ⟨rfl,rfl⟩
    exact D.hexagon_fresh a b lt.ne
  apply D.three_with_new_corner a b (base_turn (by have := a.size; omega))
    (base_turn (by have := b.size; omega))
    (outside_of_lt a.size lt u v (normalize a.pos (D.area_eq a b)))
  simpa using rational_turn (1/n)

theorem fresh_all (three : Fintype.card K = 3) (h : 3 ≤ (freshOwners G Q).card) (i : K) :
    ∃ p, trueCorner (Q i) p ∧ ¬ trueCorner G p := by
  have eq := eq_univ_of_card _ (le_antisymm (card_le_univ _) (three.symm ▸ h))
  have h : i ∈ freshOwners G Q := eq.symm ▸ mem_univ i
  simp only [freshOwners,mem_filter,mem_univ,true_and] at h
  exact h

include D in
theorem new_corner_six (a : Regular H m L) (b : Regular G 6 M) (lt : m < 6)
    (three : Fintype.card K = 3) (i : K) :
    ∃ p, trueCorner (Q i) p ∧ ¬ trueCorner G p :=
  fresh_all three (D.hexagon_fresh a b lt.ne) i

include D in
theorem new_corner (a : Regular H m L) (b : Regular G n M) (lt : m < n)
    (_u : ¬ (m = 3 ∧ n = 6)) (v : ¬ (m = 4 ∧ n = 12))
    (three : Fintype.card K = 3) (i : K) :
    ∃ p, trueCorner (Q i) p ∧ ¬ trueCorner G p :=
  fresh_all three (D.fresh_except_twelve a b lt v) i

end
end PolygonDissection.Research.RowGraph.Diagram
