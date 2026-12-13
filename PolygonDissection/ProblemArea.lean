import PolygonDissection.RigidAffineColumns
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Analysis.Convex.Combination

/-! Measure interpretation of the scalar area equality. This module is
independent of finite certificates and of the leaf realization argument.
Target build and axiom audit required. -/
namespace PolygonDissection.ProblemArea
open ProblemStatement ProblemNormalization MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

/-- Explicit product of the one-dimensional Lebesgue measures. -/
def planeVolume : Measure Plane :=
  (volume : Measure ℝ).prod (volume : Measure ℝ)

theorem planeVolume_eq_volume : planeVolume = (volume : Measure Plane) :=
  (Measure.volume_eq_prod ℝ ℝ).symm

local instance : Measure.IsAddHaarMeasure planeVolume := by
  unfold planeVolume
  infer_instance

def area (P : Set Plane) : ℝ≥0∞ := planeVolume P

theorem square_volume (s : ℝ) (hs : 0 ≤ s) :
    area (square s) = ENNReal.ofReal (s^2) := by
  have he : square s = Icc 0 s ×ˢ Icc 0 s := by
    ext p
    change (0 ≤ p.1 ∧ p.1 ≤ s ∧ 0 ≤ p.2 ∧ p.2 ≤ s) ↔
      ((0 ≤ p.1 ∧ p.1 ≤ s) ∧ (0 ≤ p.2 ∧ p.2 ≤ s))
    tauto
  rw [he, area, planeVolume, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul hs, pow_two]

/-- Right unit triangle, including its boundary. -/
def unitRight : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}

theorem unitRight_hull :
    convexHull ℝ ({(0,0),(1,0),(0,1)} : Set Plane) = unitRight := by
  apply Subset.antisymm
  · apply convexHull_min
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num [unitRight]
    · intro x hx y hy a b ha hb hab
      change 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1+x.2 ≤ 1 at hx
      change 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1+y.2 ≤ 1 at hy
      change 0 ≤ a*x.1+b*y.1 ∧ 0 ≤ a*x.2+b*y.2 ∧
        (a*x.1+b*y.1)+(a*x.2+b*y.2) ≤ 1
      refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
        add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2),
        mul_nonneg hb (sub_nonneg.mpr hy.2.2)]
  · intro p hp
    change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1 at hp
    let w : Fin 3 → ℝ := ![1-p.1-p.2,p.1,p.2]
    let z : Fin 3 → Plane := ![(0,0),(1,0),(0,1)]
    apply mem_convexHull_of_exists_fintype w z
    · intro i
      fin_cases i <;> simp [w] <;> linarith [hp.1,hp.2.1,hp.2.2]
    · simp [w, Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp [z]
    · apply Prod.ext <;> simp [w,z,Fin.sum_univ_succ]

theorem unitRight_volume : area unitRight = ENNReal.ofReal (1/2 : ℝ) := by
  have hm : MeasurableSet unitRight := by
    unfold unitRight
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  unfold area planeVolume
  rw [Measure.prod_apply hm]
  have hf : (fun x : ℝ => (volume : Measure ℝ) (Prod.mk x ⁻¹' unitRight)) =
      (Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1-x)) := by
    funext x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · have he : Prod.mk x ⁻¹' unitRight = Icc 0 (1-x) := by
        ext y
        change (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1) ↔ (0 ≤ y ∧ y ≤ 1-x)
        constructor
        · intro h
          exact ⟨h.2.1, by linarith [h.2.2]⟩
        · intro h
          exact ⟨hx.1,h.1,by linarith [h.2]⟩
      rw [he, indicator_of_mem hx, Real.volume_Icc, sub_zero]
    · have he : Prod.mk x ⁻¹' unitRight = ∅ := by
        ext y
        change (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1) ↔ False
        constructor
        · intro h
          exact hx ⟨h.1,by linarith [h.2.1,h.2.2]⟩
        · exact False.elim
      rw [he, indicator_of_not_mem hx, measure_empty]
  rw [hf, lintegral_indicator measurableSet_Icc]
  have hle : (0:ℝ) ≤ 1 := by norm_num
  have hcont : Continuous (fun x:ℝ => 1-x) := by fun_prop
  have hi : IntegrableOn (fun x:ℝ => 1-x) (Icc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp (hcont.intervalIntegrable _ _)
  have hnn : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1), 0 ≤ 1-x :=
    (ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun _ hx => sub_nonneg.mpr hx.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]
  have h1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, integral_id]
  norm_num

theorem det_columns (u v : Plane) :
    LinearMap.det (linearColumns u v) = u.1*v.2-v.1*u.2 := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.finTwoProd_zero, Basis.finTwoProd_one,
    Basis.coe_finTwoProd_repr, linearColumns]

theorem triangle_volume (a : ℝ) (ha : 0 ≤ a) :
    area (triangle a) = ENNReal.ofReal (Real.sqrt 3*a^2/4) := by
  let u : Plane := (a,0)
  let v : Plane := (a/2,Real.sqrt 3*a/2)
  let L := linearColumns u v
  have himage : L '' unitRight = triangle a := by
    rw [← unitRight_hull, LinearMap.image_convexHull]
    unfold triangle
    congr 1
    simp only [image_insert_eq, image_singleton]
    have h0 : L (0,0) = (0,0) := by apply Prod.ext <;> simp [L,linearColumns]
    have h1 : L (1,0) = (a,0) := by apply Prod.ext <;> simp [L,u,linearColumns]
    have h2 : L (0,1) = (a/2,Real.sqrt 3*a/2) := by
      apply Prod.ext <;> simp [L,v,linearColumns]
    rw [h0,h1,h2]
  have hd : LinearMap.det L = Real.sqrt 3*a^2/2 := by
    rw [det_columns]
    dsimp [u,v]
    ring
  have hn : 0 ≤ Real.sqrt 3*a^2/2 := by positivity
  rw [← himage, area, Measure.addHaar_image_linearMap, hd, abs_of_nonneg hn]
  change ENNReal.ofReal (Real.sqrt 3*a^2/2) * area unitRight = _
  rw [unitRight_volume, ← ENNReal.ofReal_mul hn]
  congr 1
  ring

/-- Scalar equality is exactly equality of Lebesgue measures of the
two canonical polygons, not a new definition of area. -/
theorem canonical_equal_area (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    area (triangle a) = area (square s) ↔ Real.sqrt 3*a^2 = 4*s^2 := by
  rw [triangle_volume a ha, square_volume s hs]
  have h₁ : 0 ≤ Real.sqrt 3*a^2/4 := by positivity
  have h₂ : 0 ≤ s^2 := sq_nonneg s
  constructor
  · intro h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂] at h'
    linarith
  · intro h
    congr 1
    linarith

theorem rigid_det_abs (f : RigidMotion) :
    |LinearMap.det (linearColumns (f.toEquiv (1,0)-f.toEquiv (0,0))
        (f.toEquiv (0,1)-f.toEquiv (0,0)))| = 1 := by
  let u := f.toEquiv (1,0)-f.toEquiv (0,0)
  let v := f.toEquiv (0,1)-f.toEquiv (0,0)
  have hu : u.1^2+u.2^2=1 := by
    have h := f.preserves (1,0) (0,0)
    norm_num [sqDist] at h
    simpa [u] using h
  have hv : v.1^2+v.2^2=1 := by
    have h := f.preserves (0,1) (0,0)
    norm_num [sqDist] at h
    simpa [v] using h
  have huv : (u.1-v.1)^2+(u.2-v.2)^2=2 := by
    have h := f.preserves (1,0) (0,1)
    dsimp [sqDist] at h
    dsimp [u,v]
    nlinarith [h]
  have ho : u.1*v.1+u.2*v.2=0 := by nlinarith [hu,hv,huv]
  have hd : (u.1*v.2-v.1*u.2)^2 = 1 := by
    calc
      _ = (u.1^2+u.2^2)*(v.1^2+v.2^2)-(u.1*v.1+u.2*v.2)^2 := by ring
      _ = 1 := by rw [hu,hv,ho]; norm_num
  change |LinearMap.det (linearColumns u v)| = 1
  rw [det_columns]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (u.1*v.2-v.1*u.2)^2=(1:ℝ)^2 by simpa using hd) with h | h
  · rw [h,abs_one]
  · rw [h,abs_neg,abs_one]

theorem area_rigid_image (f : RigidMotion) (P : Set Plane) :
    area (f.toEquiv '' P) = area P := by
  let L := linearColumns (f.toEquiv (1,0)-f.toEquiv (0,0))
    (f.toEquiv (0,1)-f.toEquiv (0,0))
  let c := f.toEquiv (0,0)
  have he : (f.toEquiv : Plane → Plane) = (fun x => c+x) ∘ L :=
    funext (rigid_affine f)
  have ht : (fun x : Plane => c+x) '' (L '' P) =
      (fun x : Plane => -c+x) ⁻¹' (L '' P) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [add_assoc] using hy
    · intro hx
      exact ⟨-c+x,hx,by simp [← add_assoc]⟩
  have he' : f.toEquiv '' P = (fun x : Plane => c+x) '' (L '' P) := by
    simpa only [Set.image_image, Function.comp_def] using
      congrArg (fun g : Plane → Plane => g '' P) he
  unfold area
  rw [he', ht, measure_preimage_add, Measure.addHaar_image_linearMap]
  rw [show |LinearMap.det L| = 1 from rigid_det_abs f, ENNReal.ofReal_one, one_mul]

theorem placed_equal_area (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s)
    {T S : Set Plane} (hT : RigidImage (triangle a) T)
    (hS : RigidImage (square s) S) :
    area T = area S ↔ Real.sqrt 3*a^2 = 4*s^2 := by
  obtain ⟨f,rfl⟩ := hT
  obtain ⟨g,rfl⟩ := hS
  rw [area_rigid_image,area_rigid_image,canonical_equal_area a s ha hs]

/-- Alternative statement using actual equal Lebesgue area of the placed
regions. The positivity and rigid-image witnesses are unchanged. -/
def measureGeneralGoal (kind : Set Plane → Prop) : Prop :=
  ∀ a s : ℝ, 0 < a → 0 < s →
    ∀ T S : Set Plane, RigidImage (triangle a) T → RigidImage (square s) S →
      area T = area S → ¬ AtMostThree kind T S

theorem generalGoal_iff_measureGeneralGoal (kind : Set Plane → Prop) :
    GeneralGoal kind ↔ measureGeneralGoal kind := by
  constructor
  · intro h a s ha hs T S hT hS he
    exact h a s ha hs ((placed_equal_area a s ha.le hs.le hT hS).mp he) T S hT hS
  · intro h a s ha hs he T S hT hS
    exact h a s ha hs T S hT hS ((placed_equal_area a s ha.le hs.le hT hS).mpr he)

end
end PolygonDissection.ProblemArea
