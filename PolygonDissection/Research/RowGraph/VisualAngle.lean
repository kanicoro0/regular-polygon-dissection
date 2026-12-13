import PolygonDissection.DirectedAngle
import PolygonDissection.Research.RowGraph.ChordSum
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! # Angles subtended by two sides of a polygon

Separate disjoint sides to put all four differences in one open
half-plane. Their argument differences then commute over the reals.
Across a common endpoint the discrepancy is exactly the signed turn.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open DirectedAngle Equiv Finset
open scoped Classical BigOperators Real
noncomputable section

/-- Signed angle in (-π, π]. -/
def swing (u v : ℂ) : ℝ := π - turn v (-u)

variable {u v z : ℂ}

theorem swing_arg (hu : u ≠ 0) (lt : -π < v.arg-u.arg) (le : v.arg-u.arg ≤ π) :
    swing u v = v.arg-u.arg := by
  have h : turn v (-u) = π - (v.arg-u.arg) := by
    apply eq_of_phase (turn_range _ _) ⟨by linarith,by linarith⟩
    rw [turn_coe,Complex.arg_neg_coe_angle hu,Real.Angle.coe_sub,Real.Angle.coe_sub]
    abel
  rw [swing,h,sub_sub_cancel]

theorem swing_mul (hz : z ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    swing (z*u) (z*v) = swing u v := by
  rw [swing,← mul_neg,turn_mul z _ _ hz hv (neg_ne_zero.mpr hu),swing]

theorem swing_chart (h : 0 < (z*u).re) (k : 0 < (z*v).re) :
    swing u v = (z*v).arg - (z*u).arg := by
  obtain ⟨hz,hu⟩ := mul_ne_zero_iff.mp (show z*u ≠ 0 by rintro e; simp [e] at h)
  have hv : v ≠ 0 := by rintro rfl; simp at k
  have a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl h))
  have b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl k))
  rw [← swing_mul hz hu hv]
  exact swing_arg (mul_ne_zero hz hu) (by linarith) (by linarith)

theorem chart (l : ℂ →L[ℝ] ℝ) : ∃ z : ℂ, ∀ u, (z*u).re = l u := by
  refine ⟨⟨l 1,-l Complex.I⟩,fun u => ?_⟩
  have e : u.re • (1:ℂ) + u.im • Complex.I = u := by apply Complex.ext <;> simp
  conv_rhs => rw [← e,map_add,map_smul,map_smul]
  change l 1*u.re- -l Complex.I*u.im = u.re*l 1 + u.im*l Complex.I
  ring

theorem compact (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- The angle from x to y seen from a. -/
def visual (a x y : ℂ) := swing (x-a) (y-a)

theorem reciprocity {a b x y : ℂ}
    (h : Disjoint (segment ℝ a b) (segment ℝ x y)) :
    visual a x y - visual b x y = visual x a b - visual y a b := by
  obtain ⟨l,r,s,f,t,g⟩ := geometric_hahn_banach_compact_closed (convex_segment a b)
    (compact ..) (convex_segment x y) (compact ..).isClosed h
  obtain ⟨z,p⟩ := chart l
  have pos {i j} (hi : i ∈ segment ℝ a b) (hj : j ∈ segment ℝ x y) :
      0 < (z*(j-i)).re := by
    rw [p,map_sub]
    exact sub_pos.mpr ((f _ hi).trans (t.trans (g _ hj)))
  have draw {i} (hi : i ∈ segment ℝ a b) : visual i x y =
      (z*(y-i)).arg - (z*(x-i)).arg :=
    swing_chart (pos hi (left_mem_segment ..)) (pos hi (right_mem_segment ..))
  have rev {j} (hj : j ∈ segment ℝ x y) : visual j a b =
      (z*(j-b)).arg - (z*(j-a)).arg := by
    rw [visual,swing_chart (z := -z)] <;> simp only [neg_mul,← mul_neg,neg_sub]
    · exact pos (left_mem_segment ..) hj
    exact pos (right_mem_segment ..) hj
  rw [draw (left_mem_segment ..),draw (right_mem_segment ..),rev (left_mem_segment ..),
    rev (right_mem_segment ..)]
  ring

/-- Two nonzero vectors that do not point in opposite directions
have a common choice of positive horizontal coordinate. -/
theorem common_frame {u v : ℂ} (h : (0:ℂ) ∉ segment ℝ u v) :
    ∃ z : ℂ, 0 < (z*u).re ∧ 0 < (z*v).re := by
  obtain ⟨l,_,p,t⟩ := geometric_hahn_banach_point_closed (convex_segment _ _) (compact ..).isClosed h
  obtain ⟨z,k⟩ := chart l
  rw [map_zero] at p
  exact ⟨z,by rw [k]; exact p.trans (t _ (left_mem_segment ..)),
    by rw [k]; exact p.trans (t _ (right_mem_segment ..))⟩

theorem junction {a b c : ℂ} (h : (0:ℂ) ∉ segment ℝ (b-a) (c-b)) :
    visual a b c + visual c a b = swing (b-a) (c-b) := by
  obtain ⟨z,u,v⟩ := common_frame h
  have w : 0 < (z*(c-a)).re := by
    rw [← sub_add_sub_cancel c b a,mul_add,Complex.add_re]
    exact add_pos v u
  have e : visual c a b = (z*(c-b)).arg - (z*(c-a)).arg := by
    rw [visual,swing_chart (z := -z)] <;> simp only [neg_mul,← mul_neg,neg_sub]
    · exact w
    exact v
  rw [e,visual,swing_chart u w,swing_chart u v]
  ring

theorem straight_test {a b c : ℂ} (ha : a ≠ b) (hc : c ≠ b)
    (same : ∀ x ∈ segment ℝ a b, x ∈ segment ℝ b c → x = b) :
    (0 : ℂ) ∉ segment ℝ (b-a) (c-b) := by
  rintro ⟨s,t,u,v,e,h⟩
  have eq : s • a + t • b = s • b + t • c := by
    rw [smul_sub,smul_sub] at h
    linear_combination (norm := abel) -h
  have m := same _ ⟨s,t,u,v,e,rfl⟩ (eq.symm ▸ (show s • b + t • c ∈ segment ℝ b c from ⟨s,t,u,v,e,rfl⟩))
  have add : s • b + t • b = b := by rw [← add_smul,e,one_smul]
  have z : s = 0 := by
    have a' := add_right_cancel (m.trans add.symm)
    exact (smul_eq_zero.mp (show s • (a-b) = 0 by rw [smul_sub,a',sub_self])).resolve_right
      (sub_ne_zero.mpr ha)
  have t1 : t = 1 := by simpa [z] using e
  exact hc (by simpa [z,t1] using eq.symm.trans m)

end
end PolygonDissection.Research.RowGraph.Secant
