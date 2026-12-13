import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! A real positive angular gap with the same formula as
LocalCyclicOrder.gap at period 2*pi. Use Mathlib's quotient angle
only for transport; keep real representatives for finite angle sums.
Draft pending build. -/
namespace PolygonDissection.DirectedAngle
open scoped ComplexConjugate Real
noncomputable section

def turn (u v : ℂ) : ℝ :=
  Complex.arg v - Complex.arg u +
    if Complex.arg v < Complex.arg u then 2*Real.pi else 0

theorem turn_range (u v : ℂ) : 0≤turn u v ∧ turn u v<2*Real.pi := by
  have hu := Complex.arg_mem_Ioc u
  have hv := Complex.arg_mem_Ioc v
  unfold turn
  split_ifs <;> constructor <;> linarith [hu.1,hu.2,hv.1,hv.2,Real.pi_pos]

theorem turn_zero_iff (u v : ℂ) : turn u v=0 ↔ Complex.arg u=Complex.arg v := by
  have hu := Complex.arg_mem_Ioc u
  have hv := Complex.arg_mem_Ioc v
  unfold turn
  split_ifs <;> constructor <;> intro h <;>
    linarith [hu.1,hu.2,hv.1,hv.2,Real.pi_pos]

theorem turn_coe (u v : ℂ) :
    (turn u v : Real.Angle) = (Complex.arg v : Real.Angle)-(Complex.arg u : Real.Angle) := by
  unfold turn
  split_ifs <;> simp only [Real.Angle.coe_add,Real.Angle.coe_sub,
    Real.Angle.coe_two_pi,Real.Angle.coe_zero,add_zero]

/-- The quotient angle identifies no distinct real representatives
in the half-open interval [0,2*pi). -/
theorem eq_of_phase {x y : ℝ}
    (hx : 0≤x ∧ x<2*Real.pi) (hy : 0≤y ∧ y<2*Real.pi)
    (h : (x : Real.Angle)=(y : Real.Angle)) : x=y := by
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  rcases lt_trichotomy k 0 with hn|hz|hp
  · have hk1 : k≤-1 := by omega
    have hkr : (k:ℝ)≤-1 := by exact_mod_cast hk1
    have hh := mul_le_mul_of_nonneg_left hkr (show 0≤2*Real.pi by positivity)
    linarith [hx.1,hy.2]
  · subst k
    norm_num at hk
    linarith
  · have hk1 : 1≤k := by omega
    have hkr : (1:ℝ)≤(k:ℝ) := by exact_mod_cast hk1
    have hh := mul_le_mul_of_nonneg_left hkr (show 0≤2*Real.pi by positivity)
    linarith [hx.2,hy.1]

theorem turn_pos_of_different_rays {u v : ℂ}
    (h : Complex.arg u≠Complex.arg v) : 0<turn u v :=
  lt_of_le_of_ne (turn_range u v).1
    (fun he => h ((turn_zero_iff u v).mp he.symm))

/-- Multiplication by a common nonzero complex number preserves the
angular gap. No independent sine/cosine transport proof is needed. -/
theorem turn_mul (q u v : ℂ) (hq : q≠0) (hu : u≠0) (hv : v≠0) :
    turn (q*u) (q*v)=turn u v := by
  apply eq_of_phase (turn_range _ _) (turn_range _ _)
  rw [turn_coe,turn_coe,Complex.arg_mul_coe_angle hq hu,
    Complex.arg_mul_coe_angle hq hv]
  abel

/-- Reflection reverses the order of the two rays, preserving the
piece's interior angle (including reflex angles). -/
theorem turn_conj (u v : ℂ) : turn (conj v) (conj u)=turn u v := by
  apply eq_of_phase (turn_range _ _) (turn_range _ _)
  rw [turn_coe,turn_coe,Complex.arg_conj_coe_angle,Complex.arg_conj_coe_angle]
  abel

theorem turn_opposite (u : ℂ) (hu : u≠0) : turn u (-u)=Real.pi := by
  apply eq_of_phase (turn_range _ _) ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  rw [turn_coe,Complex.arg_neg_coe_angle hu]
  abel

theorem turn_positive_scale (u v : ℂ) (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    turn ((a:ℂ)*u) ((b:ℂ)*v)=turn u v := by
  unfold turn
  rw [Complex.arg_real_mul u ha,Complex.arg_real_mul v hb]

theorem turn_sin (u v : ℂ) :
    Real.sin (turn u v)=Real.sin (Complex.arg v-Complex.arg u) := by
  unfold turn
  split_ifs
  · rw [Real.sin_add,Real.sin_two_pi,Real.cos_two_pi]
    ring
  · rw [add_zero]

theorem turn_cos (u v : ℂ) :
    Real.cos (turn u v)=Real.cos (Complex.arg v-Complex.arg u) := by
  unfold turn
  split_ifs
  · rw [Real.cos_add,Real.sin_two_pi,Real.cos_two_pi]
    ring
  · rw [add_zero]

theorem turn_det (u v : ℂ) :
    ‖u‖*‖v‖*Real.sin (turn u v)=u.re*v.im-u.im*v.re := by
  rw [turn_sin,Real.sin_sub]
  calc
    _ = (‖u‖*Real.cos (Complex.arg u))*(‖v‖*Real.sin (Complex.arg v)) -
        (‖u‖*Real.sin (Complex.arg u))*(‖v‖*Real.cos (Complex.arg v)) := by ring
    _ = _ := by simp only [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]

theorem turn_dot (u v : ℂ) :
    ‖u‖*‖v‖*Real.cos (turn u v)=u.re*v.re+u.im*v.im := by
  rw [turn_cos,Real.cos_sub]
  calc
    _ = (‖u‖*Real.cos (Complex.arg u))*(‖v‖*Real.cos (Complex.arg v)) +
        (‖u‖*Real.sin (Complex.arg u))*(‖v‖*Real.sin (Complex.arg v)) := by ring
    _ = _ := by simp only [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]

end
end PolygonDissection.DirectedAngle
