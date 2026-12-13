import PolygonDissection.Research.RowGraph.Separated

/-! # The unique two-unit deficit at equality

The gap here uses every straight mark, unlike the cost used in
proving separation. No choice of a marked path is required.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)

include a b

theorem share_pos {C} (hit : D.hit C) : 0 < D.share m n C := by
  have hm := a.size
  have hn := b.size
  have u : 0 < A m := by have := A_cases hm; omega
  have v : 0 < A n := by have := A_cases hn; omega
  unfold share
  unfold Diagram.hit at hit
  rcases Nat.add_pos_iff_pos_or_pos.mp hit with l|r <;> positivity

theorem gap_nonneg {C} (pure : ¬D.mixed C) : 0 ≤ D.gap m n C := by
  by_cases tree : D.disk C
  · have pos := D.share_pos a b (D.disk_corners C tree)
    obtain ⟨z,e⟩ := D.even_gap a b pure
    have lo : (-1:ℝ) < z := by
      rw [gap,show chi D.source C.val = 1 from tree,Int.cast_one] at e
      linarith [Nat.cast_nonneg (α := ℝ) (D.eCount C)]
    have nn : (0:ℤ) ≤ z := by
      have : (-1:ℤ) < z := by exact_mod_cast lo
      omega
    rw [e]
    positivity
  have le := D.chi_le C
  unfold disk at tree
  have np : (chi D.source C.val : ℝ) ≤ 0 := by
    exact_mod_cast (show chi D.source C.val ≤ 0 by omega)
  have sh : 0 ≤ D.share m n C := by unfold share; positivity
  rw [gap]
  linarith [Nat.cast_nonneg (α := ℝ) (D.eCount C)]

theorem gap_sum :
    ∑ C, D.gap m n C = ((4*(Fintype.card K:ℤ) - m - n - 4 + (A m + A n : ℕ) : ℤ):ℝ) := by
  have hm := a.size
  have hn := b.size
  have total : ∑ C, D.share m n C = (A m:ℝ) + A n := by
    simp only [share,r,sCount]
    rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div,← sum_div,← Nat.cast_sum,← Nat.cast_sum,
      D.sum_card,D.sum_card,D.left_size a,D.right_size b,div_self (by positivity : (m:ℝ) ≠ 0),
      div_self (by positivity : (n:ℝ) ≠ 0),mul_one,mul_one]
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b] at e
  have eq := congrArg (fun z : ℤ => (z:ℝ)) e
  dsimp at eq
  simp only [gap,eCount,sum_add_distrib,sum_sub_distrib,total,← mul_sum,← Int.cast_sum,
    D.sum_chi,← Nat.cast_sum,D.sum_card]
  push_cast at eq ⊢
  linarith

variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)

include win eq

theorem gap_two : ∑ C, D.gap m n C = 2 := by
  have w : W m n = A m + A n := by unfold W at *; omega
  rw [D.gap_sum a b,show 4*(Fintype.card K:ℤ) - m - n - 4 + (A m + A n : ℕ) = 2 by omega]
  norm_num

variable (pure : D.separate)
include pure

theorem gap_le (C : D.Cluster) : D.gap m n C ≤ 2 :=
  (single_le_sum (f := D.gap m n) (fun t _ => D.gap_nonneg a b (pure t))
    (mem_univ C)).trans_eq (D.gap_two a b win eq)

theorem gap_cases (C : D.Cluster) : D.gap m n C = 0 ∨ D.gap m n C = 2 := by
  have nn := D.gap_nonneg a b (pure C)
  have le := D.gap_le a b win eq pure C
  obtain ⟨z,e⟩ := D.even_gap a b (pure C)
  have lo : (0:ℤ) ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by linarith)
  have hi : z ≤ 1 := by exact_mod_cast (show (z:ℝ) ≤ 1 by linarith)
  rcases (show z = 0 ∨ z = 1 by omega) with h|h <;> simp [e,h]

theorem single_gap : ∃! C, D.gap m n C = 2 := by
  obtain ⟨C,h⟩ : ∃ C, D.gap m n C = 2 := by
    by_contra! no
    have z := sum_eq_zero (s := (univ : Finset D.Cluster))
      (fun c _ => (D.gap_cases a b win eq pure c).resolve_right (no c))
    linarith [D.gap_two a b win eq]
  refine ⟨C,h,?_⟩
  intro T hT
  by_contra ne
  have l := two_le_total (D.gap m n) (fun t => D.gap_nonneg a b (pure t)) ne
  linarith [D.gap_two a b win eq]

theorem nontree_marks {C} (hit : D.hit C) (nd : ¬D.disk C) :
    2 * (D.eCount C:ℝ) ≤ D.gap m n C := by
  have h := D.gap_le a b win eq pure C
  have pos := D.share_pos a b hit
  have le := D.chi_le C
  unfold disk at nd
  have np : (chi D.source C.val : ℝ) ≤ 0 := by
    exact_mod_cast (show chi D.source C.val ≤ 0 by omega)
  rw [gap] at h ⊢
  have lt : D.eCount C < 2 := by exact_mod_cast (show (D.eCount C:ℝ) < 2 by linarith)
  have gg := D.gap_cases a b win eq pure C
  rw [gap] at gg
  have one : (D.eCount C:ℝ) ≤ 1 := by exact_mod_cast (show D.eCount C ≤ 1 by omega)
  rcases gg with g|g <;> linarith [Nat.cast_nonneg (α := ℝ) (D.eCount C)]

end
end PolygonDissection.Research.RowGraph.Diagram
