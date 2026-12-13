import PolygonDissection.Research.RowGraph.Motion

/-! # The contribution of a regular clockwise circuit

Use the common turn and side length, without fixing a coordinate
system for the host. A centre computed separately at each side is
the same at the next side. No premise about the centre is needed.
-/
namespace PolygonDissection.Research.RowGraph
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

namespace Aligned

/-- The positive counterclockwise step of a regular j-gon. -/
def step (j : ℕ) := rot (2 / (j : ℝ) * π)

/-- Cotangent of the half angle, expressed in the field of the step. -/
def slope (z : ℂ) := (1 + z.re) / z.im

theorem step_pos {j : ℕ} (h : 3 ≤ j) : 0 < (step j).im := by
  rw [step,im_rot]
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  have t : (2:ℝ) < j := by exact_mod_cast (show 2 < j by omega)
  exact mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by positivity)).mpr t)

theorem unit_sum {z : ℂ} (h : ‖z‖ = 1) : z.re*z.re + z.im*z.im = 1 := by
  rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]

theorem numerator_pos {z : ℂ} (h : ‖z‖ = 1) (ne : z.im ≠ 0) : 0 < 1 + z.re := by
  nlinarith [unit_sum h,sq_pos_of_ne_zero ne]

theorem slope_pos {j : ℕ} (h : 3 ≤ j) : 0 < slope (step j) :=
  div_pos (numerator_pos (rot_norm _) (step_pos h).ne') (step_pos h)

theorem step_mem {A : Subfield ℝ} {j : ℕ} (h : 2 / (j : ℝ) ∈ allowed A) :
    slope (step j) ∈ A :=
  A.div_mem (A.add_mem A.one_mem h.1) h.2

/-- Vector from a clockwise side's start to its centre, in the
coordinates of that side. -/
def offset (z : ℂ) (L : ℝ) : ℂ := ⟨L/2,-(slope z/2)*L⟩

theorem offset_eq {z : ℂ} (h : ‖z‖ = 1) (nz : z.im ≠ 0) (L : ℝ) :
    offset z L - offset z L * conj z = (L : ℂ) := by
  have a : slope z * z.im = 1 + z.re := div_mul_cancel₀ _ nz
  have b : slope z * (1 - z.re) = z.im := by
    apply mul_right_cancel₀ nz
    rw [mul_right_comm,a]
    nlinarith only [unit_sum h]
  apply Complex.ext <;>
    simp only [offset,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  · linear_combination L / 2 * a
  linear_combination -L / 2 * b

variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

theorem centered {z : ℂ} (hz : slope z ∈ A) {L : ℝ} {u p q : ℂ} (hu : ‖u‖ = 1)
    (side : q-p = (L : ℂ) * u) :
    edge l (p - (p + offset z L * u)) (q - (p + offset z L * u)) =
      -(slope z / 2 * (l L)^2) := by
  have line : (q - (p + offset z L * u)) - (p - (p + offset z L * u)) = (L : ℂ) * u := by
    rw [sub_sub_sub_cancel_right,side]
  have t : conj u * (p - (p + offset z L * u)) = -offset z L := by
    rw [sub_add_cancel_left,mul_neg,mul_left_comm,unit_cancel hu,mul_one]
  have hs : slope z / 2 ∈ A := A.div_mem hz (by simpa only [one_add_one_eq_two] using A.add_mem A.one_mem A.one_mem)
  rw [horizontal l hu line,t,Complex.neg_im]
  simp only [offset,neg_mul,neg_neg,hom l hs,sq,mul_assoc]

/-- The centre may be chosen separately on each orbit of the
permutation. It is derived from the two local edge equations. -/
theorem circuit {X : Type*} [Fintype X] (σ : Equiv.Perm X) (p : X → ℂ) {j : ℕ}
    (hj : 3 ≤ j) (ok : 2 / (j : ℝ) ∈ allowed A) {L : ℝ}
    (len : ∀ i, ‖p (σ i) - p i‖ = L)
    (turn : ∀ i, dir (p (σ (σ i)) - p (σ i)) = conj (step j) * dir (p (σ i) - p i)) :
    ∑ i, edge l (p i) (p (σ i)) = -(Fintype.card X * (slope (step j) / 2 * (l L)^2)) := by
  let u (i) := dir (p (σ i) - p i)
  let c (i) := p i + offset (step j) L * u i
  have side (i) : p (σ i) - p i = (L : ℂ) * u i := by
    rw [← len i]
    exact (norm_dir_mul _).symm
  have next (i) : u (σ i) = conj (step j) * u i := turn i
  have same (i) : c (σ i) = c i := by
    unfold c
    rw [next,eq_add_of_sub_eq' (side i),← offset_eq (z := step j) (rot_norm _)
      (step_pos hj).ne' L]
    ring
  let F (i) := form l (u i) (-c i) (p i)
  have corr (i) : form l (u i) (-c i) (p (σ i)) = F (σ i) := by
    have ht := (allowed A).neg_mem ok
    have e := change_frame l ht (u i) (-c i) (p (σ i))
    rw [neg_mul,rot_neg] at e
    rw [show F (σ i) = form l (u (σ i)) (-c (σ i)) (p (σ i)) from rfl,next,same]
    exact e.symm
  have each (i) : edge l (p i) (p (σ i)) + F (σ i) - F i = -(slope (step j) / 2 * (l L)^2) := by
    have e := centered l (step_mem ok) (norm_dir _) (side i)
    change edge l (p i - c i) (p (σ i) - c i) = _ at e
    rw [sub_eq_add_neg,sub_eq_add_neg,edge_translate] at e
    rw [← corr]
    exact e
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp,add_sub_cancel_right,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg] at sum
  exact sum

end Aligned
end
end PolygonDissection.Research.RowGraph
