import PolygonDissection.Research.RowGraph.RegularHull
import PolygonDissection.Research.Filling.Domains
import PolygonDissection.Research.RowGraph.FaceCurvature

/-! # Recovering the circumcircle from intrinsic dissection data

Start at any oriented side. Reading the exterior boundary backwards
gives a progression with multiplier the positive root. The hull of
this progression is determined by its frontier in the simple host.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open EndpointGeometry LeafRigidCorners LeafTrueEdges DirectedAngle

variable {X : Type*} {L : ℝ}

theorem unit_distance {u : ℂ} (hu : ‖u‖ = 1) :
    ‖u-1‖^2 = 2*(1-u.re) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,hu]
  simp
  ring

theorem disk_diameter {p q} (hp : p ∈ polygon c a n)
    (hq : q ∈ polygon c a n) : sqDist p q ≤ (2*‖a‖)^2 := by
  have bound : ‖vector p q‖ ≤ 2*‖a‖ := by
    rw [vector_diff,← sub_sub_sub_cancel_right (coord q) (coord p) c,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (radial_distance hq) (radial_distance hp))
  have h := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [vector_size,Real.sq_sqrt (by unfold sqDist; positivity)] at h
  exact h

theorem forward_step (h : 3 ≤ n) : step n - 1 ≠ 0 := by
  intro e
  have i := step_pos h
  rw [sub_eq_zero.mp e,Complex.one_im] at i
  exact (lt_irrefl _ i)

theorem reverse_step (σ : Equiv.Perm X) (z : X → ℂ)
    (len : ∀ i, ‖z (σ i) - z i‖ = L)
    (turn : ∀ i, dir (z (σ (σ i)) - z (σ i)) = conj (step n) * dir (z (σ i) - z i))
    (i : X) :
    z (σ.symm (σ.symm i)) - z (σ.symm i) = step n * (z (σ.symm i) - z i) := by
  have atStep (j : X) : step n * (z (σ (σ j)) - z (σ j)) = z (σ j) - z j := by
    have eq (x) : z (σ x) - z x = (L:ℂ) * dir (z (σ x) - z x) := by
      rw [← len x]
      exact (norm_dir_mul _).symm
    rw [eq (σ j),turn j]
    conv_rhs => rw [eq j]
    calc
      _ = (conj (step n) * step n) * (L:ℂ) * dir (z (σ j) - z j) := by ring
      _ = _ := by rw [unit_cancel (u := step n) (rot_norm _),one_mul]
  have h := atStep (σ.symm (σ.symm i))
  simp only [Equiv.apply_symm_apply] at h
  rw [← neg_sub (z (σ.symm i)),← h,← mul_neg,neg_sub]

theorem progression (h : 3 ≤ n) (σ : Equiv.Perm X) (z : X → ℂ)
    (len : ∀ i, ‖z (σ i) - z i‖ = L)
    (turn : ∀ i, dir (z (σ (σ i)) - z (σ i)) = conj (step n) * dir (z (σ i) - z i))
    (x : X) (pos : 0 < L) :
    ∃ c a : ℂ, a ≠ 0 ∧ sideLength a n = L ∧
      ∀ i : ℕ, z ((σ.symm ^ i) x) = c + a * step n ^ i := by
  let u := z (σ.symm x) - z x
  let b := u / (step n - 1)
  have mul : b * (step n - 1) = u := div_mul_cancel₀ _ (forward_step h)
  have size : sideLength b n = L := by
    rw [sideLength,← norm_mul,mul]
    dsimp [u]
    rw [← norm_neg,neg_sub,← len (σ.symm x),Equiv.apply_symm_apply]
  have ne : b ≠ 0 := by
    intro eq
    rw [sideLength,eq,norm_zero,zero_mul] at size
    exact pos.ne size
  have diff (i : ℕ) :
      z (σ.symm ((σ.symm ^ i) x)) - z ((σ.symm ^ i) x) = step n ^ i * u := by
    induction i with
    | zero => simp [u]
    | succ i ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,reverse_step σ z len turn,ih,pow_succ',mul_assoc]
  refine ⟨z x-b,b,ne,size,?_⟩
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,eq_add_of_sub_eq (diff i),ih,← mul,pow_succ]
    ring

/-- A clockwise walk suffices. We need neither convexity nor
the assertion that the walk already exhausts the boundary. -/
theorem canonical_of_sides {H : Set Plane} (s : SimplePolygon H) (h : 3 ≤ n)
    (a : Equilateral H L) (σ : Equiv.Perm X) (z : X → Plane)
    (side : ∀ i, trueEdge H (z i) (z (σ i)))
    (turn : ∀ i, dir (vector (z (σ i)) (z (σ (σ i)))) =
      conj (step n) * dir (vector (z i) (z (σ i)))) (x : X) :
    ∃ c b : ℂ, b ≠ 0 ∧ sideLength b n = L ∧ H = polygon c b n := by
  have length (i : X) : ‖coord (z (σ i)) - coord (z i)‖ = L :=
    (vector_size ..).trans (a.length _ _ (side i))
  obtain ⟨c,b,hb,len,prog⟩ := progression h σ (fun i => coord (z i)) length turn x a.pos
  refine ⟨c,b,hb,len,?_⟩
  have vert (i : Fin n) : vertex c b n i = z ((σ.symm ^ i.val) x) := by
    rw [← pt_coord (z _),prog]
    rfl
  have adj (i : Fin n) : vertex c b n (ProblemStatement.next i) =
      z (σ.symm ((σ.symm ^ i.val) x)) := by
    rw [← pt_coord (z _),← Equiv.Perm.mul_apply,← pow_succ',prog,pow_succ,
      vertex,radial_next,radial,mul_assoc]
  apply Filling.determined s (compact ..) ⟨_,center_inside c hb h⟩
  rw [frontier_eq c hb h]
  apply Set.iUnion_subset
  intro i
  rw [ProblemStatement.edge,vert,adj,segment_symm]
  simpa only [Equiv.apply_symm_apply] using
    (side (σ.symm ((σ.symm ^ i.val) x))).2.2.2.1

end
end PolygonDissection.Research.RowGraph.RegularHull

namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open LeafRealPieces LeafTrueRuns LeafDirectionalBoundary LeafProjectedArea LeafActualCongruence
open Aligned RegularHull
open scoped ComplexConjugate Real

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => FaceStops w none
local notation "σ" => faceStep w none

include B w

theorem canonical {m : ℕ} {L : ℝ} (h : Regular H m L) :
    ∃ c a : ℂ, a ≠ 0 ∧ sideLength a m = L ∧ H = polygon c a m := by
  have pos : 0 < Fintype.card X := (B.face_count w h.toEquiangular).symm ▸
    (show 0 < m by have := h.size; omega)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  exact canonical_of_sides B.host h.size h.toEquilateral σ (fun i => w.edges.p i.val)
    (fun i => B.true_side w i.property) (B.clockwise w h.toEquiangular) x

end Tiling

section
variable {H : Set Plane} {m : ℕ} {L : ℝ}

/-- Equal lengths turn the two weak inequalities into a recognition criterion. -/
theorem RegularHull.of_turnBound_le (s : SimplePolygon H) (size : 3 ≤ m)
    (count : Nat.card {p // trueCorner H p} ≤ m) (bound : TurnBound H m)
    (a : Equilateral H L) :
    ∃ c b : ℂ, b ≠ 0 ∧ sideLength b m = L ∧ H = polygon c b m := by
  obtain ⟨w,_,n,side,t⟩ := bound.exterior s (by omega) count
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (FaceStops w none) by omega)).1
  exact canonical_of_sides s size a (faceStep w none) (fun j => w.edges.p j.val)
    side (fun j => clockwise_turn w j.val (t (faceStep w none j))) x

end

/-- An intrinsic regular host is exactly a convex hull of equally
spaced points, including the specified side length. -/
theorem RegularHull.characterization {H : Set Plane} {m : ℕ} {L : ℝ} (hm : 3 ≤ m) :
    SimplePolygon H ∧ Convex ℝ H ∧ RowGraph.Regular H m L ↔
      ∃ c a : ℂ, a ≠ 0 ∧ sideLength a m = L ∧ H = polygon c a m := by
  constructor
  · rintro ⟨s,_,r⟩
    exact RegularHull.of_turnBound_le s hm r.count.le r.turnBound r.toEquilateral
  rintro ⟨c,a,ha,rfl,rfl⟩
  exact ⟨simple c ha hm,convex c a m,regular c ha hm⟩

end
end PolygonDissection.Research.RowGraph
