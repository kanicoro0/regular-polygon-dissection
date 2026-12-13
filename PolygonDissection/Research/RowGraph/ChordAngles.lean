import PolygonDissection.Research.RowGraph.RegularFrame

/-! # Inscribed angles from squared unit directions

Squaring the direction removes both choices of orientation.
No choice of an argument for the radius and no assumption on
the order of three vertices around the circle are needed.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open CellOrientation EndpointGeometry

theorem square_dir (z : ℂ) : dir z ^ 2 * conj z = z := by
  calc
    _ = dir z * (dir z * conj (((‖z‖ : ℂ)) * dir z)) := by rw [norm_dir_mul,pow_two,mul_assoc]
    _ = (‖z‖ : ℂ) * dir z * (conj (dir z) * dir z) := by
      rw [map_mul,Complex.conj_ofReal]; ring
    _ = z := by rw [unit_cancel (norm_dir _),mul_one,norm_dir_mul]

theorem chord_direction {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ne : v ≠ u) (a : ℂ) :
    dir (a * (v-u)) ^ 2 * conj a = -(a * u * v) := by
  apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr ne))
  rw [mul_assoc,← map_mul,square_dir,map_sub]
  linear_combination a*u*(unit_cancel hv) - a*v*(unit_cancel hu)

theorem direction_power (c a : ℂ) (i j : Fin n)
    (ne : vertex c a n i ≠ vertex c a n j) :
    (dir (vector (vertex c a n i) (vertex c a n j)) ^ 2) ^ n * conj a ^ n = (-a)^n := by
  have neq : step n ^ j.val ≠ step n ^ i.val := by
    intro e
    exact ne (by rw [vertex,vertex,radial,radial,e])
  have each (r : ℕ) : (step n ^ r) ^ n = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,(step_primitive (Nat.zero_lt_of_lt i.isLt)).pow_eq_one,one_pow]
  rw [vector_diff,vertex,vertex,coord_pt,coord_pt,add_sub_add_left_eq_sub,radial,radial,
    ← mul_sub,← mul_pow,chord_direction (unit_power ..) (unit_power ..) neq]
  simp only [← neg_mul, mul_pow, each, mul_one]

theorem integral_turn {t : ℝ} (eq : (rot t ^ 2) ^ n = 1) :
    ∃ z : ℤ, (n : ℝ) * (t / π) = z := by
  have h : rot (n * (t + t)) = 1 := by
    rw [pow_two,← rot_add] at eq
    simpa only [rot,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul] using eq
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨z,?_⟩
  have e := congrArg Complex.im hz
  norm_num [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.intCast_im,Complex.intCast_re] at e
  rw [← mul_div_assoc,div_eq_iff Real.pi_ne_zero]
  linarith

theorem inscribed (ha : a ≠ 0) (i j k : Fin n)
    (hj : vertex c a n i ≠ vertex c a n j) (hk : vertex c a n i ≠ vertex c a n k) :
    ∃ z : ℤ, (n:ℝ) * (DirectedAngle.turn (vector (vertex c a n i) (vertex c a n j))
      (vector (vertex c a n i) (vertex c a n k)) / π) = z := by
  apply integral_turn
  apply mul_right_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr ha))
  rw [one_mul,← direction_power c a i j hj,← mul_assoc,← mul_pow,← mul_pow _ _ 2,dir_turn]
  exact (direction_power c a i k hk).trans (direction_power c a i j hj).symm

end
end PolygonDissection.Research.RowGraph.RegularHull
