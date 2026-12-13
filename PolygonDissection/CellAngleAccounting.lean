import PolygonDissection.DirectedAngle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

/-! Local VD demand, before transferring from raw occurrences to the
existing owner-tagged true corners. Flat sectors have zero shifted
weight, so the angle balance does not require a separate flat count.
This is not a second component-balance or VD-graph definition.
Draft pending build. -/
namespace PolygonDissection.CellAngleAccounting
open scoped BigOperators
noncomputable section

def shifted (a : ℝ) : ℝ := a / (Real.pi/6) - 6

theorem shifted_flat : shifted Real.pi=0 := by
  unfold shifted
  field_simp [Real.pi_ne_zero]
  <;> ring

variable {H : Type*} [Fintype H]

/-- Local real angular sum, with the exterior and the true-piece
corners selected as disjoint subfinsets. Every other sector is flat.
The omitted flat sectors need not be counted. -/
theorem shifted_budget (a : H → ℝ) (K X : Finset H)
    (hdis : Disjoint K X)
    (hflat : ∀ d, d∉K → d∉X → a d=Real.pi)
    (hsum : ∑ d, a d=2*Real.pi) :
    (∑ d ∈ K, shifted (a d)) =
      12-6*(Fintype.card H : ℝ)-(∑ d ∈ X, shifted (a d)) := by
  classical
  have hp (d : H) : shifted (a d) =
      (if d∈K then shifted (a d) else 0) +
      (if d∈X then shifted (a d) else 0) := by
    by_cases hk : d∈K
    · have hx : d∉X := fun hx => Finset.disjoint_left.mp hdis hk hx
      simp [hk,hx]
    · by_cases hx : d∈X
      · simp [hk,hx]
      · simp [hk,hx,hflat d hk hx,shifted_flat]
  have he : (∑ d, shifted (a d)) =
      (∑ d∈K, shifted (a d))+(∑ d∈X, shifted (a d)) := by
    calc
      _ = ∑ d : H, ((if d∈K then shifted (a d) else 0) +
          (if d∈X then shifted (a d) else 0)) :=
        Finset.sum_congr rfl (fun d _ => hp d)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        have hK : Finset.univ.filter (fun d : H => d∈K)=K := by ext; simp
        have hX : Finset.univ.filter (fun d : H => d∈X)=X := by ext; simp
        rw [← Finset.sum_filter,← Finset.sum_filter,hK,hX]
  have htot : (∑ d, shifted (a d))=12-6*(Fintype.card H : ℝ) := by
    unfold shifted
    rw [Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,hsum]
    have h12 : 2*Real.pi/(Real.pi/6)=12 := by
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [← div_eq_mul_inv]
    have heq : 2*Real.pi/(Real.pi*6⁻¹)=12 := by
      rw [← div_eq_mul_inv Real.pi 6]
      exact h12
    rw [heq]
    simp [mul_comm]
  rw [htot] at he
  linarith

/-- Interior vertices: the whole contribution is integral even before
the individual corner angles have been proved integral. -/
theorem interior_budget (a : H → ℝ) (K : Finset H)
    (hflat : ∀ d, d∉K → a d=Real.pi)
    (hsum : ∑ d, a d=2*Real.pi) :
    (∑ d∈K, shifted (a d))=12-6*(Fintype.card H : ℝ) := by
  simpa using shifted_budget a K ∅ (by simp) (fun d hd _ => hflat d hd) hsum

/-- Exterior vertices: subtract just the exterior sector. The
remaining demand depends on the raw degree and the actual target
angle, not the number of suppressed flat piece sectors. -/
theorem exterior_budget (a : H → ℝ) (K : Finset H) (e : H)
    (he : e∉K) (g : ℝ)
    (hext : a e=2*Real.pi-g)
    (hflat : ∀ d, d∉K → d≠e → a d=Real.pi)
    (hsum : ∑ d, a d=2*Real.pi) :
    (∑ d∈K, shifted (a d))=g/(Real.pi/6)-6*((Fintype.card H : ℝ)-1) := by
  classical
  have hd : Disjoint K ({e} : Finset H) := by
    rw [Finset.disjoint_left]
    intro d hd hm
    have h := Finset.mem_singleton.mp hm
    exact he (h ▸ hd)
  have h := shifted_budget a K {e} hd
    (fun d hk hx => hflat d hk (fun h => hx (Finset.mem_singleton.mpr h))) hsum
  simp only [Finset.sum_singleton,hext] at h
  unfold shifted at h ⊢
  have h12 : 2*Real.pi/(Real.pi/6)=12 := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [sub_div,h12] at h
  linarith


/-- The intrinsic straightness bridge needs only this numerical
equivalence. The existing leaf-side locallyStraight definition and
two-cell neighborhood provide the geometric converse. -/
theorem turn_pi_iff_opposite (u v : ℂ) (hu : u≠0) (hv : v≠0) :
    DirectedAngle.turn u v=Real.pi ↔
      ∃ k : ℝ, 0<k ∧ v=(k:ℂ)*(-u) := by
  constructor
  · intro h
    have hc := DirectedAngle.turn_coe u v
    rw [h] at hc
    have hphase : (Complex.arg v : Real.Angle)=(Complex.arg (-u) : Real.Angle) := by
      rw [Complex.arg_neg_coe_angle hu]
      exact (sub_eq_iff_eq_add.mp hc.symm).trans (add_comm _ _)
    have ha := congrArg Real.Angle.toReal hphase
    rw [(Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc v)),
      (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc (-u)))] at ha
    have hs := (Complex.arg_eq_arg_iff (neg_ne_zero.mpr hu) hv).mp ha.symm
    exact ⟨‖v‖/‖-u‖,div_pos (norm_pos_iff.mpr hv)
      (norm_pos_iff.mpr (neg_ne_zero.mpr hu)),by simpa only [Complex.ofReal_div] using hs.symm⟩
  · rintro ⟨k,hk,rfl⟩
    have h := DirectedAngle.turn_positive_scale u (-u) 1 k zero_lt_one hk
    simpa only [Complex.ofReal_one,one_mul,DirectedAngle.turn_opposite u hu] using h

/-- For distinct rays, exchanging their order takes the complementary
positive turn. This includes the exterior angle at a target corner. -/
theorem turn_complement (u v : ℂ) (hne : Complex.arg u≠Complex.arg v) :
    DirectedAngle.turn u v+DirectedAngle.turn v u=2*Real.pi := by
  unfold DirectedAngle.turn
  rcases lt_or_gt_of_ne hne with h|h <;> split_ifs <;> linarith

/-- The actual target angles can be checked by dot/determinant values,
without calculating the argument of each ray separately. -/
theorem turn_of_trig (u v : ℂ) (a : ℝ) (ha : 0≤a ∧ a<2*Real.pi)
    (hc : Real.cos (DirectedAngle.turn u v)=Real.cos a)
    (hs : Real.sin (DirectedAngle.turn u v)=Real.sin a) :
    DirectedAngle.turn u v=a :=
  DirectedAngle.eq_of_phase (DirectedAngle.turn_range u v) ha (Real.Angle.cos_sin_inj hc hs)


/-- An actual exterior sector of k grid units supplies integer
demand directly. This avoids an intermediate interior-angle parameter
and does not count omitted flat sectors. -/
theorem exterior_grid_budget (a : H → ℝ) (K : Finset H) (e : H)
    (he : e∉K) (k : ℤ)
    (hext : a e=(k:ℝ)*(Real.pi/6))
    (hflat : ∀ d, d∉K → d≠e → a d=Real.pi)
    (hsum : ∑ d, a d=2*Real.pi) :
    (∑ d∈K, shifted (a d))=
      ((18-6*(Fintype.card H : ℤ)-k : ℤ):ℝ) := by
  classical
  have hd : Disjoint K ({e} : Finset H) := by
    rw [Finset.disjoint_left]
    intro d hd hm
    have h := Finset.mem_singleton.mp hm
    exact he (h ▸ hd)
  have h := shifted_budget a K {e} hd
    (fun d hk hx => hflat d hk (fun h => hx (Finset.mem_singleton.mpr h))) hsum
  have he' : shifted (a e)=(k:ℝ)-6 := by
    unfold shifted
    rw [hext,mul_div_cancel_right₀ _ (show Real.pi/6≠0 by positivity)]
  rw [Finset.sum_singleton,he'] at h
  push_cast
  linarith

end
end PolygonDissection.CellAngleAccounting
