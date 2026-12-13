import PolygonDissection.Research.RowGraph.MirrorPhase
import PolygonDissection.Research.RowGraph.Site

/-! # The sign at a real junction and the two folds of an exterior row -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable (h : RayUnique w)
local notation "σ" => follow w h
open Equiv.Perm

open Aligned
local notation "Δ" => roll w h

theorem fold_dir (i : X) (e : Fold w h i) :
    dir (chord w (σ i)) = -dir (chord w i) := by
  obtain ⟨c,n,eq⟩ := fold_ratio w h i e
  rw [← dir_neg (chord_ne w _),show chord w (σ i) = ((-c:ℝ):ℂ) * -chord w i by
    rw [eq,Complex.ofReal_neg,neg_mul_neg]]
  exact congrArg rot (Complex.arg_real_mul _ (neg_pos.mpr n))

theorem straight_dir (i : X) (e : ¬Fold w h i) :
    dir (chord w (σ i)) = dir (chord w i) := by
  obtain ⟨c,n,eq⟩ := straight_ratio w h i e
  rw [eq]
  exact congrArg rot (Complex.arg_real_mul _ n)

include B
theorem gap_dir {i : Loose w} (e : Missing w h i) :
    dir (chord w (σ i.val)) = -dir (chord w i.val) :=
  fold_dir w h _ ((B.rim_fold w h ((B.rim_cycle w h).mpr
    ⟨σ i.val,sameCycle_apply_right.mpr .rfl,e⟩)).mpr (.inr e))

theorem roll_dir (i : Loose w) :
    dir (chord w (Δ i).val) =
      if Missing w h i ∨ ¬Fold w h i.val then dir (chord w i.val) else -dir (chord w i.val) := by
  rw [roll_val]
  by_cases e : Missing w h i
  · have t := (B.rim_fold w h (B.exterior_rim w e)).mpr (.inl e)
    rw [if_pos e,if_pos (Or.inl e),fold_dir w h _ t,B.gap_dir w h e,neg_neg]
  rw [if_neg e]
  by_cases t : Fold w h i.val
  · rw [if_neg (by tauto),fold_dir w h _ t]
  rw [if_pos (Or.inr t),straight_dir w h _ t]

end Tiling

open Aligned
/-- A choice of axes on the host plane only. No piece direction is
required in this hypothesis. -/
def RationalSides (H : Set Plane) : Prop :=
  ∀ ⦃x y⦄, trueEdge H x y → IsOfFinOrder (dir (vector x y))

theorem Tiling.rim_direction {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
    (B : Tiling H P) (w : Raw (withExterior H P)) (h : RayUnique w)
    (r : RationalSides H) {i : Loose w} (e : Missing w h i) : IsOfFinOrder (dir (chord w i.val)) := by
  have d : IsOfFinOrder (dir (chord w (follow w h i.val))) := r (B.true_side w e)
  rwa [B.gap_dir w h e,Phase.root_minus] at d

namespace Diagram

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open EndpointGeometry LeafGeometricPairing LeafActualVD LeafSlotPairing
open LeafPairTransport LeafActualCongruence LeafRigidOrientation
open Aligned
open scoped ComplexConjugate

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

theorem bearing_next (i : D.Intervals) :
    D.bearing ((N).next i) =
      if (N).gap i ∨ (N).mark i then D.bearing i else -D.bearing i := by
  rw [D.wire_track]
  cases i with
  | inl i =>
    rw [tracks,(Track.inl _ _).gap,(Track.inl _ _).mark,D.axes₁.gap_iff p,
      D.axes₁.mark_iff p D.left]
    exact (D.left.roll_dir D.t D.ht i).trans (by split_ifs <;> rfl)
  | inr i =>
    rw [tracks,(Track.inr _ _).gap,(Track.inr _ _).mark,D.axes₂.gap_iff p,
      D.axes₂.mark_iff p D.right]
    exact (D.right.roll_dir D.s D.hs i).trans (by split_ifs <;> rfl)

theorem shore_next (i : D.Intervals) : (N).kind ((N).next i) = (N).kind i := by
  rw [D.wire_track]; cases i <;> rfl

theorem phase_link (b c : ℂ) (i : D.Intervals) (a : Bool) (h : ¬(N).gap i) :
    D.readState (Phase.read b c) ((N).next i,false) (!a) =
      (if (N).mark i then -1 else 1) * D.readState (Phase.read b c) (i,true) a := by
  rw [D.read_port p,D.read_port p,D.shore_next,D.bearing_next]
  by_cases m : (N).mark i <;> simp [m,h,Phase.read_neg]

variable (a : RationalSides H) (b : RationalSides G)
include a b

theorem bearing_gap (i) (g : (N).gap i) : IsOfFinOrder (D.bearing i) := by
  rw [D.wire_track,tracks] at g
  cases i with
  | inl i =>
    rw [(Track.inl _ _).gap,D.axes₁.gap_iff p] at g
    exact D.left.rim_direction D.t D.ht a g
  | inr i =>
    rw [(Track.inr _ _).gap,D.axes₂.gap_iff p] at g
    exact D.right.rim_direction D.s D.hs b g

theorem bearing_fixed {d} (e : (N).join d = d) : IsOfFinOrder (D.bearing d.1) := by
  have g := ((N).join_eq d).mp e
  have s := D.bearing_gap p a b _ g
  rw [← (N).port_at d]
  cases d.2
  · rw [Track.port_false]
    dsimp only
    rw [D.bearing_next,if_pos (Or.inl g)]
    exact s
  exact s

end Diagram

end
end PolygonDissection.Research.RowGraph
