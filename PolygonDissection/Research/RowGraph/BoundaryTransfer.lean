import PolygonDissection.Research.RowGraph.BoundaryValue
import PolygonDissection.Research.RowGraph.Selection

/-! # Transporting projected area with arbitrary rigid motions

First sum the contributions as differences of potentials on rows.
Read the boundary values on all free edges. On exact pairs we may
use any antisymmetric correction. Under a common change of origin it
suffices to control exceptional angles on the selected cycles.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealAngleFiber LeafVDAngleBalance LeafRealPieces LeafVertexProjection
open LeafTreeSupport CornerDeletion
open scoped BigOperators
open LeafDirectionalBoundary Aligned
open scoped ComplexConjugate

section
variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q)
local notation "X" => Corner w.data
variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

/-- A potential may be chosen independently on each straight row.
Summing its differences over the *true* edges then gives zero, including
the exterior occurrences. No common subdivision of a row is needed. -/
theorem Charts.telescope {h : RayUnique w} (C : Charts w h) {G : Type*} [AddCommGroup G]
    (v : X → G) (F : Axis → Plane → G)
    (step : ∀ i, v i = F (C.line i) (w.edges.p i) - F (C.line i) (w.edges.q i)) :
    (∑ i : Side w, v i.val) + ∑ j : Piece w, v j.val = 0 := by
  let R (i) := F (C.line i) (w.edges.p i)
  have eq (i) : v i = R i - R (follow w h i) := by
    rw [step]
    unfold R
    rw [follow_point,← C.same i _ (Equiv.Perm.sameCycle_apply_right.mpr .rfl)]
  let u : {i : X // ¬w.edges.owner i = none} ≃ Piece w :=
    Equiv.subtypeEquivRight (fun i => by
      change w.edges.owner i ≠ none ↔ ∃ k, w.edges.owner i = some k
      cases w.edges.owner i <;> simp)
  rw [← Equiv.sum_comp u (fun j : Piece w => v j.val)]
  refine (Fintype.sum_subtype_add_sum_subtype (fun i => w.edges.owner i = none) v).trans ?_
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (follow w h) R,sub_self]

/-- In row coordinates the second coordinate is constant and the
projected area is its product with the difference of first coordinates. -/
theorem Charts.balance {h : RayUnique w} (C : Charts w h) (o : Plane) :
    edgeFace w (shifted l o) none +
      ∑ x : Piece w, shifted l o ((system w).p x) ((system w).q x) = 0 := by
  let F (A : Axis) (x : Plane) :=
    l (conj A.dir * (coord A.origin - coord o)).im * l (A.atPoint x)
  apply C.telescope w (fun i => shifted l o (w.edges.p i) (w.edges.q i)) F
  intro i
  let B := C.line i
  have im : (conj B.dir * (coord (w.edges.p i) - coord o)).im =
      (conj B.dir * (coord B.origin - coord o)).im := by
    apply sub_eq_zero.mp
    rw [← Complex.sub_im,← mul_sub,sub_sub_sub_cancel_right,
      show coord (w.edges.p i) - coord B.origin = _ from (C.along i).1]
    rw [mul_left_comm,unit_cancel B.unit,mul_one,Complex.ofReal_im]
  rw [shifted,Aligned.horizontal l B.unit (by
    rw [sub_sub_sub_cancel_right]
    exact B.difference (C.along i).1 (C.along i).2),im,map_sub]
  dsimp only [F,B]
  ring

end

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafSlotPairing LeafActualVD
open LeafActualCongruence LeafGeometricPairing
open scoped Real

variable {S : D.Cluster → Prop} (sel : D.Selection S)

include sel in
theorem step_selected (x : Piece D.t) :
    D.selected S (.inl (realStep D.t x)) ↔ D.selected S (.inl x) :=
  (sel.both (.inl x)).symm

theorem read_angle (x : Piece D.t) :
    D.angle (D.edge (.inl x,false)) = rawAngle D.t.data x.val.val / π := by
  let e := D.edge (.inl x,false)
  have eq : LeafRealAngleFiber.raw D.t.data D.t.cornerEquivalence (D.leftCorner e) = x.val := by
    apply D.t.cornerEquivalence.injective
    rw [LeafRealAngleFiber.raw,Equiv.apply_symm_apply,D.t.corner_coordinates]
    apply Subtype.ext
    exact Prod.ext (realOwner_spec D.t.edges Option.some x).symm rfl
  rw [angle,eq]

theorem match_oriented (x : Piece D.t) :
    let g := f (D.T.owner x)
    (D.S.p (D.matchEdge x),D.S.q (D.matchEdge x)) = if LeafRigidOrientation.orientation g = 1
      then (g.toEquiv (D.T.p x),g.toEquiv (D.T.q x))
      else (g.toEquiv (D.T.q x),g.toEquiv (D.T.p x)) := by
  let y := D.matchEdge x
  let g := f (D.T.owner x)
  have own : D.S.owner y = D.T.owner x := (matchFun_spec D.T D.S f D.move x).1
  have he : g.toEquiv '' withExterior H P x.val.val.1 = withExterior G Q y.val.val.1 := by
    have ex : x.val.val.1 = some (D.T.owner x) := realOwner_spec D.t.edges Option.some x
    have ey : y.val.val.1 = some (D.S.owner y) := realOwner_spec D.s.edges Option.some y
    rw [ex,ey,own]
    exact D.move _
  exact oriented_image D.t D.s g x.val y.val he (matchFun_spec D.T D.S f D.move x).2

variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

open Finset

/-- A correction is allowed to depend on the *individual* true edge.
It vanishes on the free edges and cancels on exact pairs. -/
theorem cancel_correction (v : D.AllEdges → ℝ)
    (zero : ∀ x, D.cutEdge x = x → v x = 0)
    (opp : ∀ x, D.cutEdge x ≠ x → v (D.cutEdge x) = -v x) :
    (∑ x, v (.inl x)) = ∑ y, v (.inr y) := by
  let g (x : D.AllEdges) := if placement x then -v x else v x
  have z {x} (e : D.cutEdge x = x) : g x = 0 := by simp [g,zero x e]
  have total : ∑ x, g x = 0 := by
    apply sum_involution (fun x _ => D.cutEdge x) _ (fun _ _ h => mt z h)
      (fun _ _ => mem_univ _) (fun x _ => D.cut_inv x)
    intro x _
    by_cases e : D.cutEdge x = x
    · simp [e,z e]
    dsimp only [g]
    rw [← (D.cut_opposite e).1,opp x e]
    split <;> simp
  rw [Fintype.sum_sum_type] at total
  change (∑ x, v (.inl x)) + (∑ y, -v (.inr y)) = 0 at total
  rwa [sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at total

/-- An antisymmetric correction vanishing on free edges has equal
sums on both shores. There is no subdivision of an exact pair. -/
theorem full_cancellation (v : Plane → Plane → ℝ) (rev : ∀ p q, v q p = -v p q)
    (fixed : ∀ x, D.cutEdge x = x →
      v (LeafActualPairing.p D.T D.S x) (LeafActualPairing.q D.T D.S x) = 0) :
    (∑ x, v (D.T.p x) (D.T.q x)) = ∑ y, v (D.S.p y) (D.S.q y) := by
  apply D.cancel_correction (fun x => v (LeafActualPairing.p D.T D.S x)
    (LeafActualPairing.q D.T D.S x)) fixed
  intro x e
  rw [← (D.cut_opposite e).2.1,← (D.cut_opposite e).2.2,rev]

/-- Read the projected area in the chart of each placement. -/
def view (o : Bool → Plane) (x : D.AllEdges) :=
  shifted l (o (placement x)) (LeafActualPairing.p D.T D.S x) (LeafActualPairing.q D.T D.S x)

theorem view_reverse (o : Bool → Plane) (x : D.AllEdges) (e : D.cutEdge x ≠ x) :
    D.view l o (D.cutEdge x) = -D.view l o x := by
  obtain ⟨h,i,j⟩ := D.cut_opposite e
  unfold view
  rw [← h,← i,← j,shifted,shifted,Aligned.reverse]

/-- Any boundary readout with the correct values on free edges and
opposite values on exact pairs gives the same difference of areas. -/
theorem compare_boundary (o : Bool → Plane) (read : D.AllEdges → ℝ)
    (free : ∀ x, D.cutEdge x = x → read x = D.view l o x)
    (pairs : ∀ x, D.cutEdge x ≠ x → read (D.cutEdge x) = -read x)
    (eq : (∑ x, read (.inl x)) = ∑ y, read (.inr y)) :
    edgeFace D.t (shifted l (o false)) none = edgeFace D.s (shifted l (o true)) none := by
  have total := D.cancel_correction (fun x => D.view l o x - read x)
    (fun x h => sub_eq_zero.mpr (free x h).symm) (fun x h => by
      dsimp only
      rw [D.view_reverse l o x h,pairs x h]; ring)
  rw [sum_sub_distrib,sum_sub_distrib,eq,sub_left_inj] at total
  have a : edgeFace D.t (shifted l (o false)) none + ∑ x, D.view l o (.inl x) = 0 :=
    D.axes₁.balance D.t l _
  have b : edgeFace D.s (shifted l (o true)) none + ∑ y, D.view l o (.inr y) = 0 :=
    D.axes₂.balance D.s l _
  rw [total] at a
  exact add_right_cancel (a.trans b.symm)

include sel in
/-- Selected cycles may contain exceptional angles provided the
corresponding owners send the first chosen origin to the second. -/
theorem selected_transfer (o : Bool → Plane)
    (meet : ∀ e : D.E, S (D.cluster (D.source e)) → D.angle e ∉ allowed A →
      (f e.val.1).toEquiv (o false) = o true) :
    edgeFace D.t (shifted l (o false)) none = edgeFace D.s (shifted l (o true)) none := by
  refine D.compare_boundary l o (fun x => if D.selected S x then D.view l o x else 0)
    (fun _ h => if_pos (D.select_free sel h)) ?_ ?_
  · intro x e
    simp only [D.select_cut sel,D.view_reverse l o x e]
    split <;> simp
  rw [← Equiv.sum_comp D.matchEdge]
  have shift := selected_origins D.t l (fun x => D.selected S (.inl x))
    (D.step_selected sel) (fun _ => -coord (o false))
    (fun i => -coord ((f i).toEquiv.symm (o true))) (by
      intro x h bad
      rw [← D.read_angle] at bad
      exact congrArg (fun a => -coord a) ((Equiv.eq_symm_apply _).mpr (meet (D.edge (.inl x,false)) h bad)))
  refine shift.trans ?_
  apply sum_congr rfl
  intro x _
  exact if_congr (D.select_match sel x).symm (oriented_shift l _ (o true) (D.match_oriented x)).symm rfl

include sel in
theorem exterior_transfer
    (angles : ∀ e, S (D.cluster (D.source e)) → D.angle e ∈ allowed A) :
    edgeFace D.t (value l) none = edgeFace D.s (value l) none := by
  rw [← shifted_zero]
  exact D.selected_transfer sel l (fun _ => (0,0)) (fun e h bad => (bad (angles _ h)).elim)

theorem usual_transfer (l : ℝ →ₗ[(⊤ : Subfield ℝ)] ℝ) :
    edgeFace D.t (value l) none = edgeFace D.s (value l) none :=
  D.exterior_transfer D.select_all l (fun _ _ => all_allowed _)

end Diagram

end
end PolygonDissection.Research.RowGraph
