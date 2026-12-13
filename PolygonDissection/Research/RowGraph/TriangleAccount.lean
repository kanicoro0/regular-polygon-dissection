import PolygonDissection.Research.RowGraph.TreeReturns

/-! # Three corners in one component and the remaining square trees -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))


variable (a : Equiangular H 4) (b : Equiangular G 3) (three : Fintype.card K = 3)
    {U : D.Cluster} (tri : D.sCount U = 3)

/-- Every triangle corner is in the same vertex component. Every
component has an even number of square corners. -/
theorem triangle_cluster (A : Equiangular H 4) (B : Equiangular G 3) :
    (∃ U, D.sCount U = 3) ∧ ∀ C, D.r C = 2 * D.squarePairs C := by
  have units (C) : D.sCount C % 3 = 0 ∧ D.r C = 2 * D.squarePairs C := by
    obtain ⟨_,eq⟩ := D.regular_units A B C 6 3 2 (by norm_num) (by norm_num)
    unfold squarePairs
    omega
  refine ⟨?_,fun C => (units C).2⟩
  have sum : ∑ C, D.sCount C = 3 := (D.sum_card _).trans (D.right_size B)
  by_contra! n
  have zero (C) (_ : C ∈ (univ : Finset D.Cluster)) : D.sCount C = 0 := by
    have e := (single_le_sum (f := D.sCount) (s := univ)
      (fun _ _ => Nat.zero_le _) (mem_univ C)).trans_eq sum
    have := (units C).1
    specialize n C
    omega
  rw [sum_eq_zero zero] at sum
  contradiction

def branches (T : D.Cluster) := (univ.erase T).filter D.disk

local notation "V" => D.branches U

theorem in_branches {C} : C ∈ V ↔ C ≠ U ∧ D.disk C := by simp [branches]

/-- Charge one unit to each tree off the distinguished component.
The unspent amount on the distinguished component is kept even
when no equality statement is needed. -/
theorem branch_sum (w : D.Cluster → ℕ) (pos : ∀ C ∈ V, 1 ≤ w C) :
    (V).card + w U ≤ ∑ C, w C ∧
      ((V).card + w U = ∑ C, w C → ∀ C, C ≠ U → ¬D.disk C → w C = 0) := by
  have h (C) (m : C ∈ univ.erase U) : (if D.disk C then 1 else 0) ≤ w C := by
    split
    · exact pos C (mem_filter.mpr ⟨m,by assumption⟩)
    exact Nat.zero_le _
  have count : (V).card = ∑ C ∈ univ.erase U, if D.disk C then 1 else 0 := by
    simp [branches,sum_boole]
  rw [← sum_erase_add _ w (mem_univ U),count]
  refine ⟨Nat.add_le_add_right (sum_le_sum h) _,fun eq C ne nd => ?_⟩
  exact ((sum_eq_sum_iff_of_le h).mp (Nat.add_right_cancel eq) C
    (mem_erase.mpr ⟨ne,mem_univ _⟩)).symm.trans (if_neg nd)

include b tri

theorem off_triangle {C} (ne : C ≠ U) : D.sCount C = 0 := by
  have sum : ∑ B, D.sCount B = 3 := (D.sum_card _).trans (D.right_size b)
  have u := sum_erase_add _ D.sCount (mem_univ U)
  rw [sum,tri] at u
  exact sum_eq_zero_iff.mp (show ∑ B ∈ univ.erase U, D.sCount B = 0 by omega) C
    (mem_erase.mpr ⟨ne,mem_univ C⟩)

include a three

theorem branch_pair {C} (h : C ∈ V) :
    D.squarePairs C = 1 ∧ 1 ≤ D.squareEnds p C ∧
    ∃ x ∈ C.val, x ∈ D.marks ∧ D.side x = true := by
  obtain ⟨ne,tr⟩ := D.in_branches.mp h
  have off := D.off_triangle b tri ne
  obtain ⟨r,ret⟩ := D.square_tree p tr a off three.le
  refine ⟨by rw [squarePairs,r],ret,D.opposite_mark C false (D.left_turn a) off ?_⟩
  change (C.val ∩ D.hostSet false).card = 2 at r
  unfold disk at tr
  rw [r,tr]
  push_cast
  linarith [(Nat.cast_nonneg (α := ℝ) (D.eCount C))]

theorem branch_bound : (V).card + D.squareEnds p U ≤ (N).oddEnds false := by
  rw [← D.sum_square_ends]
  exact (D.branch_sum (D.squareEnds p) (fun _ h => (D.branch_pair p a b three tri h).2.1)).1

omit three in
theorem branch_size :
    (V).card + D.squarePairs U ≤ 2 ∧
      ((V).card + D.squarePairs U = 2 → ∀ C, C ≠ U → ¬D.disk C → D.r C = 0) := by
  have pairs := (D.triangle_cluster a b).2
  have pos (C) (h : C ∈ V) : 1 ≤ D.squarePairs C := by
    obtain ⟨ne,tr⟩ := D.in_branches.mp h
    have r := D.disk_corners C tr
    rw [pairs,D.off_triangle b tri ne] at r
    omega
  have l := D.branch_sum D.squarePairs pos
  rw [D.sum_square_pairs a pairs] at l
  exact ⟨l.1,fun eq C ne nd => by rw [pairs,l.2 eq C ne nd,Nat.mul_zero]⟩

omit tri in
theorem branch_marks (T : D.Cluster) :
    D.marks.card % 2 = 1 ∧ D.marks.card ≤ 3 + 2 * (D.branches T).card ∧
    (D.marks.card = 3 + 2 * (D.branches T).card →
      D.disk T ∧ ∀ C, ¬D.disk C → chi D.source C.val = 0) := by
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b,three] at e
  let h (C : D.Cluster) := chi D.source C.val
  let g (C : D.Cluster) : ℤ := if D.disk C then 1 else 0
  have le (C) (_ : C ∈ univ.erase T) : h C ≤ g C := by
    have := D.chi_le C
    unfold h g disk
    split <;> omega
  have u := sum_erase_add _ h (mem_univ T)
  rw [show ∑ C, h C = euler D.V D.E from D.sum_chi] at u
  have count : ∑ C ∈ univ.erase T, g C = ((D.branches T).card : ℤ) := by
    rw [show g = fun C => if D.disk C then (1:ℤ) else 0 from rfl,sum_boole,branches]
  have t := sum_le_sum le
  have w : h T ≤ 1 := D.chi_le T
  refine ⟨by omega,by omega,fun f => ?_⟩
  have tr : h T = 1 := by omega
  refine ⟨tr,fun C nd => ?_⟩
  have ne : C ≠ T := fun l => nd (l.symm ▸ (show D.disk T from tr))
  exact ((sum_eq_sum_iff_of_le le).mp (by omega) _ (mem_erase.mpr ⟨ne,mem_univ C⟩)).trans
    (if_neg nd)

omit three in
theorem branch_parity (tr : D.disk U) (zero : D.squareEnds p U = 0) :
    ((N).oddEnds false + (N).oddCycles + D.squarePairs U) % 2 = 0 := by
  have par (C) (_ : C ∈ (univ : Finset D.Cluster)) :
      2 ∣ D.squareEnds p C + D.oddLoops p C + D.squarePairs C +
        (if C = U then D.squarePairs U else 0) := by
    split
    · next h =>
      rw [h,D.disk_no_loops p tr,zero]
      omega
    next h =>
      have t := (D.square_parity p a C (D.off_triangle b tri h)).2
      omega
  have e := dvd_sum par
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,D.sum_square_ends,D.sum_loops,
    D.sum_square_pairs a (D.triangle_cluster a b).2] at e
  simp only [sum_ite_eq',mem_univ,if_true] at e
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
