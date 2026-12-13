import PolygonDissection.ProblemNormalizationTransport

/-! Gnorm: independent common-similarity normalization. Pending target build. -/
namespace PolygonDissection.ProblemNormalization
open ProblemStatement Set
noncomputable section

def dilation (c : ℝ) (hc : c ≠ 0) : Plane ≃ Plane where
  toFun p := (c*p.1,c*p.2)
  invFun p := (p.1/c,p.2/c)
  left_inv p := by apply Prod.ext <;> dsimp <;> field_simp
  right_inv p := by apply Prod.ext <;> dsimp <;> field_simp

theorem dilation_scale (c : ℝ) (hc : c ≠ 0) :
    ScaleLaw (dilation c hc) (c^2) := by
  intro x y
  dsimp [dilation,sqDist]
  ring

theorem dilation_square (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    dilation c hc.ne' '' square s = square (c*s) := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    change 0 ≤ x.1 ∧ x.1 ≤ s ∧ 0 ≤ x.2 ∧ x.2 ≤ s at hx
    change 0 ≤ c*x.1 ∧ c*x.1 ≤ c*s ∧ 0 ≤ c*x.2 ∧ c*x.2 ≤ c*s
    exact ⟨mul_nonneg hc.le hx.1,mul_le_mul_of_nonneg_left hx.2.1 hc.le,
      mul_nonneg hc.le hx.2.2.1,mul_le_mul_of_nonneg_left hx.2.2.2 hc.le⟩
  · intro hp
    change 0 ≤ p.1 ∧ p.1 ≤ c*s ∧ 0 ≤ p.2 ∧ p.2 ≤ c*s at hp
    refine ⟨(p.1/c,p.2/c),?_,?_⟩
    · exact ⟨div_nonneg hp.1 hc.le,(div_le_iff₀ hc).2 (by simpa [mul_comm] using hp.2.1),
        div_nonneg hp.2.2.1 hc.le,(div_le_iff₀ hc).2 (by simpa [mul_comm] using hp.2.2.2)⟩
    · apply Prod.ext <;> dsimp [dilation] <;> field_simp [hc.ne']

def dilationLinear (c : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun p := (c*p.1,c*p.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' t x := by apply Prod.ext <;> change _ = _ <;> simp [mul_assoc,mul_comm,mul_left_comm]

theorem dilation_triangle (a c : ℝ) (hc : c ≠ 0) :
    dilation c hc '' triangle a = triangle (c*a) := by
  change dilationLinear c '' convexHull ℝ ({(0,0),(a,0),(a/2,Real.sqrt 3*a/2)} : Set Plane) = _
  rw [LinearMap.image_convexHull]
  unfold triangle
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton]
  have h₀ : dilationLinear c (0,0) = (0,0) := by apply Prod.ext <;> dsimp [dilationLinear] <;> ring
  have h₁ : dilationLinear c (a,0) = (c*a,0) := by apply Prod.ext <;> dsimp [dilationLinear] <;> ring
  have h₂ : dilationLinear c (a/2,Real.sqrt 3*a/2) =
      (c*a/2,Real.sqrt 3*(c*a)/2) := by apply Prod.ext <;> dsimp [dilationLinear] <;> ring
  rw [h₀,h₁,h₂]

theorem normalized_side (a s : ℝ) (ha : 0 < a) (hs : 0 < s)
    (h : Real.sqrt 3*a^2 = 4*s^2) : s⁻¹*a = unitAreaSide := by
  have hr : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hr2 : (Real.sqrt (Real.sqrt 3))^2 = Real.sqrt 3 :=
    Real.sq_sqrt (Real.sqrt_nonneg 3)
  have he : (Real.sqrt (Real.sqrt 3)*a)^2 = (2*s)^2 := by
    rw [mul_pow,hr2,h]
    ring
  have hp : 0 < Real.sqrt (Real.sqrt 3)*a := mul_pos hr ha
  have hq : 0 < 2*s := by linarith
  have eq : Real.sqrt (Real.sqrt 3)*a = 2*s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact h
    · linarith
  unfold unitAreaSide
  apply (eq_div_iff hr.ne').2
  field_simp [hs.ne']
  nlinarith [eq]

theorem normalize_dissection (a s : ℝ) (ha : 0 < a) (hs : 0 < s)
    (harea : Real.sqrt 3*a^2 = 4*s^2) {T S : Set Plane}
    (hT : RigidImage (triangle a) T) (hS : RigidImage (square s) S)
    (h : AtMostThree SimplePolygon T S) :
    AtMostThree SimplePolygon (triangle unitAreaSide) (square 1) := by
  obtain ⟨f,hf⟩ := hT
  obtain ⟨g,hg⟩ := hS
  obtain ⟨n,hn,hd⟩ := h
  have hc : 0 < s⁻¹ := inv_pos.mpr hs
  let D := dilation s⁻¹ hc.ne'
  let L := f.toEquiv.symm.trans D
  let R := g.toEquiv.symm.trans D
  have hf1 : ScaleLaw f.toEquiv 1 := by intro x y; simpa using f.preserves x y
  have hg1 : ScaleLaw g.toEquiv 1 := by intro x y; simpa using g.preserves x y
  have hL : ScaleLaw L ((s⁻¹)^2) := by
    change ScaleLaw (D ∘ f.toEquiv.symm) ((s⁻¹)^2)
    simpa only [mul_one] using scaleLaw_comp f.toEquiv.symm D 1 ((s⁻¹)^2)
      (by simpa using scaleLaw_symm f.toEquiv 1 one_ne_zero hf1) (dilation_scale _ _)
  have hR : ScaleLaw R ((s⁻¹)^2) := by
    change ScaleLaw (D ∘ g.toEquiv.symm) ((s⁻¹)^2)
    simpa only [mul_one] using scaleLaw_comp g.toEquiv.symm D 1 ((s⁻¹)^2)
      (by simpa using scaleLaw_symm g.toEquiv 1 one_ne_zero hg1) (dilation_scale _ _)
  have hLi : L '' T = triangle unitAreaSide := by
    rw [← hf]
    change (D ∘ f.toEquiv.symm) '' (f.toEquiv '' triangle a) = _
    rw [Set.image_image]
    have he : (D ∘ f.toEquiv.symm) ∘ f.toEquiv = D := by
      funext x; simp [Function.comp_def]
    change ((D ∘ f.toEquiv.symm) ∘ f.toEquiv) '' triangle a = _
    rw [he]
    rw [dilation_triangle,normalized_side a s ha hs harea]
  have hRi : R '' S = square 1 := by
    rw [← hg]
    change (D ∘ g.toEquiv.symm) '' (g.toEquiv '' square s) = _
    rw [Set.image_image]
    have he : (D ∘ g.toEquiv.symm) ∘ g.toEquiv = D := by
      funext x; simp [Function.comp_def]
    change ((D ∘ g.toEquiv.symm) ∘ g.toEquiv) '' square s = _
    rw [he]
    rw [dilation_square s s⁻¹ hs hc, inv_mul_cancel₀ hs.ne']
  have hnew := dissection_transport L R ((s⁻¹)^2) (pow_ne_zero 2 hc.ne') hL hR hd
  rw [hLi,hRi] at hnew
  exact ⟨n,hn,hnew⟩

theorem general_of_simple (h : simpleGoal) : generalSimpleGoal := by
  intro a s ha hs he T S hT hS hd
  exact h (normalize_dissection a s ha hs he hT hS hd)

end
end PolygonDissection.ProblemNormalization
