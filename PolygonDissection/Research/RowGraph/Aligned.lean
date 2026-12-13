import PolygonDissection.DirectedAngle
import Mathlib.Algebra.Field.Subfield.Basic

/-! # Projected area in a frame attached to a direction

Choose a linear projection on scalar coordinates. Rotating the frame
through an allowed angle does not change the projected alternating form.
The frame itself may have arbitrary real coefficients.
-/
namespace PolygonDissection.Research.RowGraph
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

namespace Aligned

open Complex (I)

/-- Rotation through a real angle in radians. -/
def rot (t : ℝ) : ℂ := Complex.exp (t * I)

@[simp] theorem re_rot (t) : (rot t).re = Real.cos t := Complex.exp_ofReal_mul_I_re _
@[simp] theorem im_rot (t) : (rot t).im = Real.sin t := Complex.exp_ofReal_mul_I_im _
@[simp] theorem rot_norm (t) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem rot_zero : rot 0 = 1 := by simp [rot]
@[simp] theorem rot_pi : rot π = -1 := Complex.exp_pi_mul_I
@[simp] theorem rot_tau : rot (2*π) = 1 := by
  rw [rot,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
theorem rot_add (s t) : rot (s+t) = rot s * rot t := by
  rw [rot,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl
theorem rot_neg (s) : rot (-s) = conj (rot s) := by
  apply Complex.ext <;> simp
theorem unit_cancel {u : ℂ} (h : ‖u‖ = 1) : conj u * u = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  norm_num

/-- Unit direction. The value at zero is irrelevant to all line sums. -/
def dir (z : ℂ) := rot z.arg
@[simp] theorem norm_dir (z) : ‖dir z‖ = 1 := rot_norm _
@[simp] theorem norm_dir_mul (z) : (‖z‖ : ℂ) * dir z = z := Complex.norm_mul_exp_arg_mul_I _

theorem dir_of_eq {z u : ℂ} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1)
    (e : z = (r : ℂ) * u) : dir z = u := by
  have h : ‖z‖ = r := by rw [e,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have g := norm_dir_mul z
  rw [h] at g
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) (g.trans e)

theorem dir_mul {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ≠ 0) : dir (u*z) = u * dir z := by
  apply dir_of_eq (norm_pos_iff.mpr hz) (by rw [norm_mul,hu,norm_dir,mul_one])
  rw [mul_left_comm,norm_dir_mul]

theorem dir_neg {z : ℂ} (hz : z ≠ 0) : dir (-z) = -dir z := by
  simpa only [neg_one_mul] using dir_mul (u := -1) (by simp) hz

theorem dir_conj {z : ℂ} (hz : z ≠ 0) : dir (conj z) = conj (dir z) := by
  apply dir_of_eq (norm_pos_iff.mpr hz) (by rw [Complex.norm_conj,norm_dir])
  rw [← Complex.conj_ofReal ‖z‖,← map_mul,norm_dir_mul]

theorem dir_turn (u v : ℂ) : rot (DirectedAngle.turn u v) * dir u = dir v := by
  unfold DirectedAngle.turn dir
  rw [rot_add]
  split <;> simp only [rot_tau,rot_zero,mul_one,← rot_add,sub_add_cancel]

variable (A : Subfield ℝ)

/-- Rotation matrices over a real subfield, in units of π. -/
def allowed : AddSubgroup ℝ where
  carrier := {x | (rot (x * π)).re ∈ A ∧ (rot (x * π)).im ∈ A}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq,add_mul,rot_add,Complex.mul_re,Complex.mul_im] at *
    exact ⟨A.sub_mem (A.mul_mem ha.1 hb.1) (A.mul_mem ha.2 hb.2),
      A.add_mem (A.mul_mem ha.1 hb.2) (A.mul_mem ha.2 hb.1)⟩
  zero_mem' := by simp [A.one_mem,A.zero_mem]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq,neg_mul,rot_neg,Complex.conj_re,Complex.conj_im] at *
    exact ⟨ha.1,A.neg_mem ha.2⟩

theorem allowed_iff (x) : x ∈ allowed A ↔
    Real.cos (x * π) ∈ A ∧ Real.sin (x * π) ∈ A := by
  change (_ ∧ _) ↔ _
  simp only [re_rot,im_rot]

theorem one_allowed : (1 : ℝ) ∈ allowed A := by rw [allowed_iff]; simp [A.one_mem,A.zero_mem]

theorem all_allowed (x : ℝ) : x ∈ allowed ⊤ := ⟨trivial,trivial⟩

variable {A} (f : ℝ →ₗ[A] ℝ)

theorem hom {a : ℝ} (ha : a ∈ A) (t : ℝ) : f (a * t) = a * f t :=
  f.map_smul ⟨a,ha⟩ t

def det (z w : ℂ) := f z.re * f w.im - f z.im * f w.re

/-- Projection commutes with a change of aligned coordinates over A. -/
theorem det_unit {u : ℂ} (h : ‖u‖ = 1) (r : u.re ∈ A) (i : u.im ∈ A) (z w : ℂ) :
    det f (u*z) (u*w) = det f z w := by
  have t : u.re*u.re + u.im*u.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]
  simp only [det,Complex.mul_re,Complex.mul_im,map_sub,map_add,hom f r,hom f i]
  linear_combination (f z.re * f w.im - f z.im * f w.re) * t

/-- Twice the projected oriented area of a triangle from the origin,
in the frame where the unit vector u points to the right. -/
def form (u z w : ℂ) := det f (conj u*z) (conj u*w)

theorem rotate {v : ℂ} (h : ‖v‖ = 1) (u z w : ℂ) :
    form f (v*u) (v*z) (v*w) = form f u z w := by
  have e (p : ℂ) : conj (v*u) * (v*p) = conj u * p := by
    rw [map_mul,mul_mul_mul_comm,unit_cancel h,one_mul]
  rw [form,e,e,form]

theorem change_frame {t : ℝ} (ht : t ∈ allowed A) (u z w : ℂ) :
    form f (rot (t * π) * u) z w = form f u z w := by
  change _ ∧ _ at ht
  rw [form,map_mul,mul_assoc,mul_assoc]
  exact det_unit f (by rw [Complex.norm_conj,rot_norm]) (by rw [Complex.conj_re]; exact ht.1)
    (by rw [Complex.conj_im]; exact A.neg_mem ht.2) _ _

theorem reflect (u z w : ℂ) : form f (conj u) (conj z) (conj w) = -form f u z w := by
  simp only [form,← map_mul,det,Complex.conj_re,Complex.conj_im,map_neg]
  ring

theorem opposite (u z w : ℂ) : form f (-u) z w = form f u z w := by
  simpa using change_frame f (one_allowed A) u z w

theorem swap (u z w : ℂ) : form f u w z = -form f u z w := by
  unfold form det
  ring

theorem translate (u z w t : ℂ) :
    form f u (z+t) (w+t) = form f u z w + form f u t w - form f u t z := by
  simp only [form,det,mul_add,Complex.add_re,Complex.add_im,map_add]
  ring

def edge (z w : ℂ) := form f (dir (w-z)) z w

theorem form_self (u z : ℂ) : form f u z z = 0 := by
  unfold form det
  ring

@[simp] theorem edge_self (z : ℂ) : edge f z z = 0 := form_self f _ _

theorem reverse (z w : ℂ) : edge f w z = -edge f z w := by
  by_cases t : w = z
  · simp [t]
  rw [edge,← neg_sub w z,dir_neg (sub_ne_zero.mpr t),opposite,swap,edge]

theorem on_line {u z w : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (e : w-z = (r : ℂ)*u) :
    edge f z w = form f u z w := by
  rcases lt_trichotomy 0 r with h|h|h
  · rw [edge,dir_of_eq h hu e]
  · have t := sub_eq_zero.mp (show w-z = 0 by rw [e,← h]; simp)
    rw [t,edge_self,form_self]
  rw [edge,dir_of_eq (neg_pos.mpr h) (show ‖-u‖ = 1 by rw [norm_neg,hu])
    (show w-z = ((-r : ℝ) : ℂ) * -u by rw [Complex.ofReal_neg,neg_mul_neg,e]),opposite]

theorem horizontal {u z w : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (e : w-z = (r : ℂ)*u) :
    edge f z w = -(f (conj u * z).im * f r) := by
  have t : conj u * w = conj u * z + (r : ℂ) := by
    rw [eq_add_of_sub_eq' e,mul_add,mul_left_comm (conj u) (r : ℂ),unit_cancel hu,mul_one]
  rw [on_line f hu e,form,t]
  simp only [det,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,map_add]
  ring

/-- Subdivision is additive even for an arbitrary scalar projection.
The three collinear edges are measured in one frame. -/
theorem subdivision (z w v : ℂ) {r : ℝ} (e : v-z = (r : ℂ)*(w-z)) :
    edge f z w + edge f w v = edge f z v := by
  let u := dir (w-z)
  have hu : ‖u‖ = 1 := norm_dir _
  have hw : w-z = (‖w-z‖ : ℂ)*u := (norm_dir_mul _).symm
  have hv : v-z = ((r * ‖w-z‖ : ℝ) : ℂ)*u := by
    rw [Complex.ofReal_mul,mul_assoc,← hw,e]
  have ew : v-w = ((r * ‖w-z‖ - ‖w-z‖ : ℝ) : ℂ)*u := by
    rw [Complex.ofReal_sub,sub_mul,← hv,← hw]; abel
  have im : (conj u*w).im = (conj u*z).im := by
    have x : conj u*w - conj u*z = (‖w-z‖ : ℂ) := by
      rw [← mul_sub,congrArg (conj u * ·) hw,mul_left_comm,unit_cancel hu,mul_one]
    exact sub_eq_zero.mp (show _ - _ = (0:ℝ) by rw [← Complex.sub_im,x,Complex.ofReal_im])
  rw [horizontal f hu hw,horizontal f hu ew,horizontal f hu hv,im,map_sub]
  ring


end Aligned
end
end PolygonDissection.Research.RowGraph
