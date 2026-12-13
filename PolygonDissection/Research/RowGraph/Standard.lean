import PolygonDissection.Research.RowGraph.Circumcircle

/-! # Reading the intrinsic data in a Euclidean frame

A regular host with side length L can be placed with its first side
from (0,0) to (L,0). All side lengths and rigid motions use PD's
squared Euclidean distance on the pair of real coordinates.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

variable {L : ℝ} {H : Set Plane}

def turnMap (o u : ℂ) : Plane →ᵃ[ℝ] Plane where
  toFun p := pt (o + u * coord p)
  linear := {
    toFun := fun p => pt (u * coord p)
    map_add' := by
      intro x y
      apply coord_injective
      change u * (coord x + coord y) = u * coord x + u * coord y
      ring
    map_smul' := by
      intro x y
      apply Prod.ext <;> simp [pt,coord] <;> ring }
  map_vadd' := by
    intro x y
    apply coord_injective
    change o + u * (coord y + coord x) = u * coord y + (o + u * coord x)
    ring

theorem sq_norm (p q : Plane) : sqDist p q = ‖coord p - coord q‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [sqDist,Complex.normSq_apply,coord,pow_two]

def turnMotion (o u : ℂ) (h : ‖u‖ = 1) : RigidMotion where
  toEquiv := {
    toFun := turnMap o u
    invFun := fun p => pt ((coord p - o) / u)
    left_inv := by
      have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
      intro x
      apply coord_injective
      change (o + u * coord x - o) / u = coord x
      rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hu]
    right_inv := by
      have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
      intro x
      apply coord_injective
      change o + u * ((coord x - o)/u) = coord x
      rw [mul_div_cancel₀ _ hu,add_sub_cancel] }
  preserves := by
    intro x y
    rw [sq_norm,sq_norm]
    change ‖(o + u * coord x) - (o + u * coord y)‖ ^ 2 = _
    rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,h,one_mul]

theorem place (o u : ℂ) (hu : ‖u‖ = 1) (c a : ℂ) (n : ℕ) :
    RigidImage (polygon c a n) (polygon (o + u*c) (u*a) n) := by
  refine ⟨turnMotion o u hu,?_⟩
  change turnMap o u '' convexHull ℝ (Set.range (vertex c a n)) = _
  rw [AffineMap.image_convexHull,← Set.range_comp]
  unfold polygon
  apply congrArg (convexHull ℝ)
  apply congrArg Set.range
  funext i
  apply coord_injective
  change o + u * (c + a * step n ^ i.val) = (o + u*c) + u*a * step n ^ i.val
  ring

def radius (n : ℕ) (L : ℝ) := (L : ℂ) / (step n - 1)
def standard (n : ℕ) (L : ℝ) := polygon (-(radius n L)) (radius n L) n

theorem standard_image (s : SimplePolygon H) (cv : Convex ℝ H) (r : Regular H n L) :
    RigidImage (standard n L) H := by
  obtain ⟨d,b,hb,eq,rfl⟩ := (characterization r.size).mp ⟨s,cv,r⟩
  let u := b * (step n - 1) / L
  have h : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg r.pos.le]
    exact (div_eq_one_iff_eq r.pos.ne').mpr eq
  have t : u * radius n L = b := by
    have k := forward_step r.size
    have l : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.pos.ne'
    unfold u radius
    field_simp
  have g := place (d+b) u h (-(radius n L)) (radius n L) n
  rwa [mul_neg,t,add_neg_cancel_right] at g

theorem on_standard (h : 3 ≤ n) (L : ℝ) (i : Fin n) :
    vertex (-radius n L) (radius n L) n i =
      pt (L * ∑ j ∈ Finset.range i.val, step n ^ j) := by
  have e := geom_sum_mul (step n) i.val
  apply coord_injective
  change -(radius n L) + radius n L * step n ^ i.val = _
  rw [coord_pt,show -radius n L + radius n L * step n ^ i.val =
    radius n L * (step n ^ i.val - 1) by ring,← e]
  have ne := forward_step h
  unfold radius
  field_simp
  ring

theorem step_three : step 3 = ⟨-1/2,Real.sqrt 3 / 2⟩ := by
  apply Complex.ext <;> rw [step,show 2/(↑(3:ℕ):ℝ)*π = π-π/3 by push_cast;ring]
  · rw [re_rot,Real.cos_pi_sub,Real.cos_pi_div_three]
    dsimp
    ring
  rw [im_rot,Real.sin_pi_sub,Real.sin_pi_div_three]

theorem step_six : step 6 = ⟨1/2,Real.sqrt 3 / 2⟩ := by
  apply Complex.ext <;> rw [step,show 2/(↑(6:ℕ):ℝ)*π = π/3 by push_cast;ring]
  · rw [re_rot,Real.cos_pi_div_three]
  rw [im_rot,Real.sin_pi_div_three]

theorem slope_six : slope (step 6) = Real.sqrt 3 := by
  rw [Aligned.slope,step_six]
  change (1+(1:ℝ)/2)/(Real.sqrt 3/2) = _
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3)]

theorem slope_three : 3 * slope (step 3) = Real.sqrt 3 := by
  rw [Aligned.slope,step_three]
  change 3*((1+(-1:ℝ)/2)/(Real.sqrt 3/2)) = _
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3)]

theorem standard_three (L : ℝ) : standard 3 L = triangle L := by
  unfold standard polygon triangle
  apply congrArg (convexHull ℝ)
  have zero : vertex (-radius 3 L) (radius 3 L) 3 0 = (0,0) := by
    rw [on_standard (by decide)]
    simp [pt]
  have one : vertex (-radius 3 L) (radius 3 L) 3 1 = (L,0) := by
    rw [on_standard (by decide)]
    simp [pt]
  have two : vertex (-radius 3 L) (radius 3 L) 3 2 = (L/2,Real.sqrt 3*L/2) := by
    rw [on_standard (by decide)]
    ext <;> norm_num [pt,Finset.sum_range_succ,step_three] <;> ring
  ext p
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [zero,one,two]
  rintro (rfl|rfl|rfl)
  · exact ⟨0,zero⟩
  · exact ⟨1,one⟩
  exact ⟨2,two⟩

theorem standard_four (h : 0 ≤ L) : standard 4 L = square L := by
  have e : Set.range (vertex (-radius 4 L) (radius 4 L) 4) =
      ({0,L} : Set ℝ) ×ˢ ({0,L} : Set ℝ) := by
    have zero : vertex (-radius 4 L) (radius 4 L) 4 0 = (0,0) := by
      rw [on_standard (by decide)]
      simp [pt]
    have one : vertex (-radius 4 L) (radius 4 L) 4 1 = (L,0) := by
      rw [on_standard (by decide)]
      simp [pt]
    have two : vertex (-radius 4 L) (radius 4 L) 4 2 = (L,L) := by
      rw [on_standard (by decide)]
      norm_num [pt,Finset.sum_range_succ]
    have three : vertex (-radius 4 L) (radius 4 L) 4 3 = (0,L) := by
      rw [on_standard (by decide)]
      rw [show (3 : Fin 4).val = 3 from rfl,Finset.sum_range_succ]
      norm_num [pt,Finset.sum_range_succ,Complex.I_sq]
    ext ⟨x,y⟩
    simp only [Set.mem_range,Set.mem_prod,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,k⟩
      fin_cases i <;> simp [zero,one,two,three] at k <;> rcases k with ⟨rfl,rfl⟩ <;> simp
    rintro ⟨rfl|rfl,rfl|rfl⟩
    · exact ⟨0,zero⟩
    · exact ⟨3,three⟩
    · exact ⟨1,one⟩
    exact ⟨2,two⟩
  rw [standard,polygon,e,convexHull_prod,convexHull_pair,segment_eq_Icc h]
  ext p
  exact and_assoc

end
end PolygonDissection.Research.RowGraph.RegularHull
