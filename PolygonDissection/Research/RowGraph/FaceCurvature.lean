import PolygonDissection.Research.RowGraph.FaceWalk

/-! # Signed curvature on the intrinsic corners of a face -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafRawPlacement LeafProjectedArea LeafTrueEdges LeafRigidCorners
open CommonEdgeOwners EndpointGeometry LeafAngleSupply LeafCornerOccurrences
open CellOwnerWitness GeometricSubdivision CellAngularFiber CellFaceOrder
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {H : Set Plane} {m : ℕ}
    {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (i : Option K)
local notation "D" => w.data
local notation "X" => FaceStops w i
local notation "σ" => faceStep w i

/-- This is an upper bound on the change of direction. No convexity
or common edge length is imposed. -/
def TurnBound (H : Set Plane) (m : ℕ) :=
  ∀ p q r, trueEdge H p q → trueEdge H r p → q ≠ r →
    |DirectedAngle.turn (vector p q) (vector p r) - π| ≤ 2 / m * π

theorem Equiangular.turnBound (a : Equiangular H m) : TurnBound H m :=
  fun _ _ _ h g e => (a.atCorner _ _ _ h g e).le

/-- Erasing the noncorners does not change the signed total turn. -/
theorem face_curvature : ∑ x : X, (π - rawAngle D x.val.val) = Secant.curvatureSum D i := by
  let P (j : FaceCell (w.s i)) := trueCorner (Q i) (w.data.start ⟨i,j⟩)
  let g : {j // P j} → X := fun j => ⟨⟨⟨i,j.val⟩,j.property⟩,rfl⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      exact Subtype.ext (eq_of_heq ((Sigma.mk.inj (congrArg (fun t : X => t.val.val) e)).2))
    rintro ⟨⟨⟨k,y⟩,c⟩,rfl⟩
    exact ⟨⟨y,c⟩,rfl⟩
  let f (j : FaceCell (w.s i)) := π - rawAngle D ⟨i,j⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective g bij)]
  change (∑ j : {j // P j}, f j.val) = ∑ j, f j
  rw [← Fintype.sum_subtype_add_sum_subtype P f,eq_comm,add_eq_left]
  apply sum_eq_zero
  intro j _
  exact sub_eq_zero.mpr ((flat_iff D w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem ⟨i,j.val⟩).mp j.property).symm

open LeafTruePermutation

/-- With exterior orientation only an *upper* bound is needed on
the number of corners and on their turns. Every inequality is forced
to be an equality. A hypothetical immediate reversal contributes
the minimum turn and needs no separate exclusion. -/
theorem turn_saturation (posm : 0 < m) (count : Nat.card X ≤ m)
    (outside : Secant.curvatureSum w.data i = -(2 * π))
    (sides : ∀ x : X, trueEdge H (w.edges.p x.val) (w.edges.q x.val))
    (bound : TurnBound H m) :
    Nat.card X = m ∧
      ∀ x : X, rawAngle D x.val.val = π + 2 / (m : ℝ) * π := by
  rw [Nat.card_eq_fintype_card] at count ⊢
  let t := 2 / (m : ℝ) * π
  have pos : 0 < t := by dsimp [t]; positivity
  let b (x : X) := rawAngle D x.val.val - π
  have sum : ∑ x : X, b x = 2 * π := by
    have eq := (face_curvature w i).trans outside
    simp only [b,← neg_sub π,Finset.sum_neg_distrib,eq,neg_neg]
  have le (x : X) : b x ≤ t := by
    obtain ⟨x,rfl⟩ := (σ).surjective x
    let y := (σ) x
    change rawAngle D (truePerm D x.val).val - π ≤ t
    rw [chord_angle]
    by_cases e : w.edges.q (truePerm D x.val) = w.edges.p x.val
    · rw [e,(DirectedAngle.turn_zero_iff _ _).mpr rfl]
      exact (sub_nonpos.mpr Real.pi_pos.le).trans pos.le
    exact (abs_le.mp (bound _ _ _ (sides y) (sides x) e)).2
  have total : (m : ℝ)*t = 2 * π := by dsimp [t]; field_simp
  have upper : ∑ _x : X, t ≤ ∑ x : X, b x := by
    rw [sum,← total,sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) pos.le
  have exactSum := (sum_le_sum (fun x _ => le x)).antisymm upper
  refine ⟨?_,fun x => ?_⟩
  · rw [sum,← total, sum_const,card_univ,nsmul_eq_mul] at exactSum
    exact_mod_cast (mul_right_cancel₀ pos.ne' exactSum).symm
  exact sub_eq_iff_eq_add'.mp ((sum_eq_sum_iff_of_le (fun x _ => le x)).mp exactSum x (mem_univ _))

/-- The exterior of a simple polygon can be read clockwise with
the prescribed turns. Neither convexity nor equal lengths are needed. -/
theorem TurnBound.exterior (h : TurnBound H m) (s : SimplePolygon H)
    (posm : 0 < m) (count : Nat.card {p // trueCorner H p} ≤ m) :
    ∃ w : Raw (withExterior H (fun _ : Unit => H)),
      Nat.card {p // trueCorner H p} = m ∧ Nat.card (FaceStops w none) = m ∧
      (∀ x : FaceStops w none, trueEdge H (w.edges.p x.val) (w.edges.q x.val)) ∧
      ∀ x : FaceStops w none, rawAngle w.data x.val.val = π + 2/(m:ℝ)*π := by
  let P := fun _ : Unit => H
  have dis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) :=
    fun _ _ e => (e (Subsingleton.elim ..)).elim
  obtain ⟨w,_⟩ := Secant.dissection H P s (fun _ => s) (Set.iUnion_const H) dis
  have same : frontier (withExterior H P none) = frontier H := Secant.outside_frontier s
  have edge (x : FaceStops w none) : trueEdge H (w.edges.p x.val) (w.edges.q x.val) := by
    have e := face_edge w none x
    unfold trueEdge trueCorner locallyStraight at e
    rw [same] at e
    exact e
  have num : Nat.card (FaceStops w none) = Nat.card {p // trueCorner H p} := by
    refine (Nat.card_congr (face_corners w none)).trans ?_
    unfold trueCorner locallyStraight
    rw [same]
  have hd := (Secant.exterior_cover H P s.1.isClosed (Secant.simple_regular _ s)
    (fun _ => s.1.isClosed) (fun _ => Secant.simple_regular _ s) (Set.iUnion_const H) dis).2.2.2
  have out := (Secant.outside_connected w.data w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem hd none (by
      rintro (_|j) ne
      · contradiction
      exact s.1)).1
  obtain ⟨e,a⟩ := turn_saturation w none posm (num.trans_le count) out edge h
  exact ⟨w,num.symm.trans e,e,edge,a⟩

/-- A polygonal version of the maximum turn bound, with collinear
subdivision vertices ignored. -/
theorem TurnBound.le_corner_count (h : TurnBound H m) (s : SimplePolygon H) :
    m ≤ Nat.card {p // trueCorner H p} := by
  by_contra! small
  obtain ⟨w,c,_⟩ := h.exterior s (Nat.zero_lt_of_lt small) small.le
  exact small.ne c

end
end PolygonDissection.Research.RowGraph
