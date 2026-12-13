import PolygonDissection.Research.RowGraph.TreeReturns
import PolygonDissection.Research.RowGraph.HexBudget
import PolygonDissection.Research.RowGraph.JointShare

/-! # An integer budget for a square and a regular hexagon

On vertex components the numbers of square corners and hexagon
corners come in pairs and triples. The contribution below equals
half of the existing real-valued gap. -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable (a : Equiangular H 4) (b : Equiangular G 6) (three : Fintype.card K = 3)

def hexTriples (C : D.Cluster) := D.sCount C / 3
def allowance (C : D.Cluster) : ℤ :=
  ((D.squarePairs C + D.eCount C) / 2 : ℕ) + (D.hexTriples C : ℤ) - chi D.source C.val

include a b

theorem units46 (C : D.Cluster) :
    D.r C = 2 * D.squarePairs C ∧ D.sCount C = 3 * D.hexTriples C ∧
      2 * D.allowance C =
        D.squarePairs C + 2 * (D.hexTriples C : ℤ) + D.eCount C - 2 * chi D.source C.val := by
  have e := D.square_units a b C
  unfold allowance squarePairs hexTriples
  omega

theorem gap46 (C : D.Cluster) :
    D.gap 4 6 C = 2 * (D.allowance C : ℝ) := by
  obtain ⟨p,q,e⟩ := D.units46 a b C
  have t := congrArg (fun n : ℤ => (n : ℝ)) e
  rw [gap,share,p,q,show A 4 = 2 from rfl,show A 6 = 4 from rfl]
  push_cast at t ⊢
  linarith

theorem allowance_nonneg (C : D.Cluster) : 0 ≤ D.allowance C := by
  have d := D.units46 a b C
  have h := D.chi_le C
  have u := D.disk_corners C
  unfold disk at u
  omega

theorem pair_count : ∑ C, D.squarePairs C = 2 :=
  D.sum_square_pairs a fun C => (D.units46 a b C).1

theorem triple_count : ∑ C, D.hexTriples C = 2 := by
  have p : (∑ C, D.sCount C) = 6 := (D.sum_card D.rightSet).trans (D.right_size b)
  simp_rw [fun C => (D.units46 a b C).2.1,← mul_sum] at p
  omega

include three

theorem allowance_total : ∑ C, D.allowance C = 2 := by
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b,three] at e
  have h := sum_congr (rfl : (univ : Finset D.Cluster) = univ)
    (fun C _ => (D.units46 a b C).2.2)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,D.pair_count a b,D.triple_count a b,D.sum_chi,
    show ∑ C, D.eCount C = D.marks.card from D.sum_card _] at h
  omega

theorem allowance_le (C : D.Cluster) : D.allowance C ≤ 2 :=
  (single_le_sum (fun t _ => D.allowance_nonneg a b t) (mem_univ C)).trans_eq
    (D.allowance_total a b three)

theorem exhausted {B : D.Cluster} (all : D.allowance B = 2)
    {C : D.Cluster} (n : C ≠ B) : D.allowance C = 0 := by
  have z := sum_erase_add _ D.allowance (mem_univ B)
  rw [D.allowance_total a b three,all] at z
  have t := single_le_sum (fun t _ => D.allowance_nonneg a b t)
    (mem_erase.mpr ⟨n,mem_univ C⟩)
  exact le_antisymm (by omega) (D.allowance_nonneg a b C)

end
end PolygonDissection.Research.RowGraph.Diagram
