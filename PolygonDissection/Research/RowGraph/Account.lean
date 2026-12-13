import PolygonDissection.Research.RowGraph.Due

/-! # A single budget for actual rows and actual angles -/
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
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
open Finset

variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)
variable {x y : ℝ}
include a b

theorem weight_sum (sum : x + y = W m n) :
    ∑ C, (D.summary p C).weight m n x y = W m n := by
  have hm := a.size
  have hn := b.size
  simp only [Region.weight,summary,r,sCount]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div,← sum_div,← Nat.cast_sum,← Nat.cast_sum,
    D.sum_card,D.sum_card,D.left_size a,D.right_size b,div_self (by positivity : (m : ℝ) ≠ 0),
    div_self (by positivity : (n : ℝ) ≠ 0),mul_one,mul_one,sum]

def residue := (D.marks.card : ℤ) - ∑ C, (D.due p C : ℤ)

theorem decomposition (sum : x + y = W m n) :
    ∑ C, (D.summary p C).defect m n x y + D.residue p =
      ((4 * (Fintype.card K : ℤ) - m - n - 4 + W m n : ℤ) : ℝ) := by
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b] at e
  have h := congrArg (fun z : ℤ => (z : ℝ)) e
  dsimp at h
  simp only [Region.defect,D.cost_eq,sum_add_distrib,sum_sub_distrib,D.weight_sum p a b sum]
  have C : ∑ i, ((D.summary p i).χ : ℝ) = (euler D.V D.E : ℝ) := by
    rw [← Int.cast_sum]
    exact congrArg Int.cast D.sum_chi
  rw [← mul_sum,C,residue]
  push_cast at h ⊢
  linarith

omit a b
variable (pay : Wiring.Pays (D.wiring p))
include pay

theorem residue_nonneg : 0 ≤ D.residue p := by
  have h := pay.bound
  rw [← D.sum_due,D.tally_marks] at h
  rw [residue,← Nat.cast_sum]
  omega

theorem residue_closed (zero : ∀ c, ((N).record c).Closed → ((N).record c).odd = 0)
    (c : F) (hc : ((N).record c).Closed) : 2 ≤ D.residue p := by
  have h := pay.extra zero ⟨c,hc⟩
  rw [← D.sum_due,D.tally_marks] at h
  rw [residue,← Nat.cast_sum]
  omega

theorem saturated_even (eq : D.residue p = 0) (zero : ∀ C, D.returns p C = 0) :
    2 ∣ D.leftSet.card := by
  have none (c) : ((N).record c).odd = 0 := by
    have h : ((N).record c).odd ≤ D.returns p (D.tag p c) :=
      in_fibre (D.tag p) (fun z => ((N).record z).odd) (x := c) rfl
    exact Nat.eq_zero_of_le_zero (h.trans_eq (zero _))
  have he : (N).tally WalkData.charge = 2 * (N).tally WalkData.marks := by
    rw [← D.sum_due,D.tally_marks]
    rw [residue,← Nat.cast_sum] at eq
    omega
  have e := pay.tight none he
  rw [D.tally_visits] at e
  change 4 ∣ 2 * D.leftSet.card at e
  omega

end Diagram

end
end PolygonDissection.Research.RowGraph
