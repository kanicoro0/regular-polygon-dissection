import PolygonDissection.Research.RowGraph.Account

/-! # Euler budgets for triangle–hexagon and square–hexagon tilings

The local units are 60 and 30 degrees respectively. At equality
every component with a host corner is a tree, and every other
component has Euler characteristic zero.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

variable {L M : ℝ} {m : ℕ}

theorem triangle_units (a : Equiangular H 3) (b : Equiangular G 6) (C : D.Cluster) :
    (D.r C + D.sCount C) % 3 = 0 ∧
      (D.r C + 4*D.sCount C + 3*D.eCount C) % 6 = 0 := by
  obtain ⟨_,eq⟩ := D.regular_units a b C 3 1 2 (by norm_num) (by norm_num)
  omega

theorem square_units (a : Equiangular H 4) (b : Equiangular G 6) (C : D.Cluster) :
    D.r C % 2 = 0 ∧ D.sCount C % 3 = 0 ∧
      (3*D.r C + 8*D.sCount C + 6*D.eCount C) % 12 = 0 := by
  obtain ⟨_,eq⟩ := D.regular_units a b C 6 3 4 (by norm_num) (by norm_num)
  omega

variable (a : Equiangular H m) (b : Equiangular G 6) (sizes : m = 3 ∨ m = 4)

def hexLoad (m : ℕ) (C : D.Cluster) : ℤ :=
  (m - 1 : ℤ) * D.r C + 2 * D.sCount C

include a b sizes

theorem load_lower (C : D.Cluster) :
    6 * chi D.source C.val ≤ D.hexLoad m C := by
  have t := D.chi_le C
  have e := D.disk_corners C
  unfold disk at e
  unfold hexLoad
  rcases sizes with rfl|rfl
  · have h := D.triangle_units a b C
    omega
  have h := D.square_units a b C
  omega

theorem load_sum (three : Fintype.card K = 3) :
    ∑ C, (D.hexLoad m C - 6 * chi D.source C.val) =
      3 * ((m:ℤ) + 2 - D.marks.card) := by
  have h := D.euler_marks
  rw [D.left_size a,D.right_size b,three] at h
  unfold hexLoad r sCount
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    D.sum_card,D.sum_card,D.left_size a,D.right_size b,D.sum_chi]
  rcases sizes with rfl|rfl <;> omega

theorem hex_budget (three : Fintype.card K = 3) : D.marks.card ≤ m+2 := by
  have n := sum_nonneg (s := univ) (fun C _ => sub_nonneg.mpr (D.load_lower a b sizes C))
  rw [D.load_sum a b sizes three] at n
  omega

theorem loaded (three : Fintype.card K = 3) (full : D.marks.card = m+2) (C : D.Cluster) :
    D.hexLoad m C = 6 * chi D.source C.val ∧
      (D.hit C ↔ D.disk C) ∧ (¬ D.hit C → chi D.source C.val = 0) := by
  have z : ∑ C, (D.hexLoad m C - 6 * chi D.source C.val) = 0 := by
    rw [D.load_sum a b sizes three];omega
  have h := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun C _ => sub_nonneg.mpr (D.load_lower a b sizes C))).mp z C (mem_univ _))
  refine ⟨h,⟨?_,D.disk_corners C⟩,?_⟩
  · unfold hit disk
    have k := D.chi_le C
    unfold hexLoad at h
    rcases sizes with rfl|rfl <;> omega
  unfold hit
  unfold hexLoad at h
  rcases sizes with rfl|rfl <;> omega

omit a b sizes in
theorem triangle_palette (a : Equiangular H 3) (b : Equiangular G 6)
    (three : Fintype.card K = 3) (full : D.marks.card = 5) (C : D.Cluster) :
    (D.disk C ∧ D.r C + D.sCount C = 3 ∧ (D.r C + D.eCount C) % 2 = 0) ∨
    (chi D.source C.val = 0 ∧ D.r C = 0 ∧ D.sCount C = 0 ∧ D.eCount C % 2 = 0) := by
  obtain ⟨l,h,g⟩ := D.loaded a b (.inl rfl) three full C
  have u := D.triangle_units a b C
  unfold hexLoad at l
  by_cases e : D.hit C
  · left
    have k := h.mp e
    unfold disk at *
    omega
  right
  have t := g e
  unfold hit at e
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
