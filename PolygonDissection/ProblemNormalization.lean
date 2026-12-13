import PolygonDissection.ProblemStatement

/-!
Unbuilt draft. Core algebra for Gnorm; no local geometry dependencies.
Distance-square scaling implies affine interpolation, even for t outside [0,1].
The placement transport and measure/area bridge are separate obligations.
-/

namespace PolygonDissection.ProblemNormalization
open ProblemStatement

noncomputable section

def mix (a b : Plane) (t : ℝ) : Plane :=
  ((1-t)*a.1+t*b.1, (1-t)*a.2+t*b.2)

theorem sqDist_mix (z a b : Plane) (t : ℝ) :
    sqDist z (mix a b t) =
      (1-t)*sqDist z a+t*sqDist z b-t*(1-t)*sqDist a b := by
  dsimp [sqDist,mix]
  ring

theorem sqDist_mix_left (a b : Plane) (t : ℝ) :
    sqDist (mix a b t) a = t^2*sqDist a b := by
  dsimp [sqDist,mix]
  ring

theorem sqDist_mix_right (a b : Plane) (t : ℝ) :
    sqDist (mix a b t) b = (1-t)^2*sqDist a b := by
  dsimp [sqDist,mix]
  ring

theorem eq_of_sqDist_eq_zero {x y : Plane} (h : sqDist x y = 0) :
    x = y := by
  dsimp [sqDist] at h
  apply Prod.ext
  · by_contra hn
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    nlinarith [sq_nonneg (x.2-y.2)]
  · by_contra hn
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    nlinarith [sq_nonneg (x.1-y.1)]

/-- No continuity, bijectivity, or affine hypothesis is needed for this
algebraic implication. Positive scale is needed for injectivity, not here. -/
theorem preserves_mix (f : Plane → Plane) (k : ℝ)
    (h : ∀ x y, sqDist (f x) (f y) = k * sqDist x y)
    (a b : Plane) (t : ℝ) :
    f (mix a b t) = mix (f a) (f b) t := by
  apply eq_of_sqDist_eq_zero
  rw [sqDist_mix, h (mix a b t) a, h (mix a b t) b, h a b,
    sqDist_mix_left, sqDist_mix_right]
  ring

theorem rigid_preserves_mix (f : RigidMotion) (a b : Plane) (t : ℝ) :
    f.toEquiv (mix a b t) = mix (f.toEquiv a) (f.toEquiv b) t := by
  apply preserves_mix (f.toEquiv : Plane → Plane) 1
  intro x y
  simpa only [one_mul] using f.preserves x y

/-- The common scaling on both configurations cancels in the piece map.
This statement uses the actual squared-distance convention, not the
product metric. -/
def ScaleLaw (f : Plane → Plane) (k : ℝ) : Prop :=
  ∀ x y, sqDist (f x) (f y) = k * sqDist x y

theorem scaleLaw_comp (f g : Plane → Plane) (k l : ℝ)
    (hf : ScaleLaw f k) (hg : ScaleLaw g l) :
    ScaleLaw (g ∘ f) (l*k) := by
  intro x y
  change sqDist (g (f x)) (g (f y)) = (l*k)*sqDist x y
  rw [hg, hf]
  ring

theorem scaleLaw_symm (f : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hf : ScaleLaw f k) :
    ScaleLaw f.symm k⁻¹ := by
  intro x y
  have h := hf (f.symm x) (f.symm y)
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  field_simp

/-- Transport a rigid motion using two coordinate changes of the same
nonzero squared-distance scale; there is no independent rescaling. -/
def transportMotion (L R : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hL : ScaleLaw L k) (hR : ScaleLaw R k) (g : RigidMotion) :
    RigidMotion where
  toEquiv := (L.symm.trans g.toEquiv).trans R
  preserves := by
    intro x y
    change sqDist (R (g.toEquiv (L.symm x))) (R (g.toEquiv (L.symm y))) =
      sqDist x y
    rw [hR, g.preserves, scaleLaw_symm L k hk hL]
    field_simp

end
end PolygonDissection.ProblemNormalization
