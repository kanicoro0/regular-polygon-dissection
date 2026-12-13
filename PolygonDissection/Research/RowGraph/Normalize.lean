import PolygonDissection.Research.RowGraph.Standard
import PolygonDissection.ProblemNormalizationClosure

/-! # Transport to a standard frame and the unit regular hexagon

Only the placements are changed independently. The same dilation
is used for both tilings. The area identities are conclusions.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open ProblemNormalization Set
variable {k m : ℕ} {H G H' G' : Set Plane} {L M : ℝ}

theorem replace_hosts (p : RigidImage H' H) (q : RigidImage G' G)
    (h : CommonDissection SimplePolygon H G k) : CommonDissection SimplePolygon H' G' k := by
  obtain ⟨f,rfl⟩ := p
  obtain ⟨g,rfl⟩ := q
  have law (u : RigidMotion) : ScaleLaw u.toEquiv.symm 1 := by
    intro x y
    rw [one_mul,← u.preserves,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simpa only [Equiv.symm_image_image] using
    dissection_transport _ _ 1 one_ne_zero (law f) (law g) h

theorem swap_hosts (h : CommonDissection SimplePolygon H G k) :
    CommonDissection SimplePolygon G H k := by
  obtain ⟨P,f,p,u,v,h,j⟩ := h
  let Q := fun i => (f i).toEquiv '' P i
  let g := fun i => LeafRigidCorners.inverseMotion (f i)
  have move (i) : (g i).toEquiv '' Q i = P i := Equiv.symm_image_image _ _
  have simpleQ (i) : SimplePolygon (Q i) := by
    refine simplePolygon_image (f i).toEquiv 1 one_ne_zero ?_ (p i)
    exact fun x y => by rw [one_mul,(f i).preserves]
  refine ⟨Q,g,simpleQ,v,?_,j,?_⟩
  · simp_rw [move,u]
  simp_rw [move]
  exact h

/-- Construct a regular host at a prescribed length in the given frame. -/
theorem of_length (c : ℂ) (hm : 3 ≤ m) (ha : a ≠ 0) (h : sideLength a m = L) :
    SimplePolygon (polygon c a m) ∧ Convex ℝ (polygon c a m) ∧ Regular (polygon c a m) m L := by
  subst L
  exact ⟨simple c ha hm,convex c a m,regular c ha hm⟩

theorem standard_regular (hm : 3 ≤ m) (p : 0 < L) :
    SimplePolygon (standard m L) ∧ Convex ℝ (standard m L) ∧ Regular (standard m L) m L := by
  have h := forward_step hm
  apply of_length (-radius m L) hm (a := radius m L) (div_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') h)
  rw [sideLength,radius,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

theorem triangle_regular (p : 0 < L) :
    SimplePolygon (triangle L) ∧ Convex ℝ (triangle L) ∧ Regular (triangle L) 3 L := by
  rw [← standard_three]
  exact standard_regular (by decide) p

theorem square_regular (p : 0 < L) :
    SimplePolygon (square L) ∧ Convex ℝ (square L) ∧ Regular (square L) 4 L := by
  rw [← standard_four p.le]
  exact standard_regular (by decide) p

/-- Centre at the origin and first vertex at (1,0). -/
def hexagon := polygon 0 1 6

theorem six_length (a : ℂ) : sideLength a 6 = ‖a‖ := by
  have e : ‖step 6 - 1‖ ^ 2 = 1 := by
    rw [unit_distance (u := step 6) (rot_norm _),step_six]
    norm_num
  rw [sideLength,show ‖step 6 - 1‖ = 1 by nlinarith [norm_nonneg (step 6 - 1)],mul_one]

theorem hexagon_regular :
    SimplePolygon hexagon ∧ Convex ℝ hexagon ∧ Regular hexagon 6 1 := by
  exact of_length 0 (by decide) one_ne_zero (by rw [six_length,norm_one])

theorem hex_image (s : SimplePolygon G) (cv : Convex ℝ G) (b : Regular G 6 M) :
    RigidImage (polygon 0 M 6) G := by
  obtain ⟨d,x,hx,he,rfl⟩ := (characterization b.size).mp ⟨s,cv,b⟩
  rw [six_length] at he
  have u : ‖x / M‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg b.pos.le,he,div_self b.pos.ne']
  have g := place d (x/M) u 0 M 6
  rwa [mul_zero,add_zero,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr b.pos.ne')] at g

theorem dilate_hex (p : 0 < M) :
    dilation M⁻¹ (inv_pos.mpr p).ne' '' polygon 0 M 6 = hexagon := by
  change dilationLinear M⁻¹ '' convexHull ℝ (range (vertex 0 M 6)) = _
  rw [LinearMap.image_convexHull,← range_comp]
  apply congrArg (convexHull ℝ)
  apply congrArg Set.range
  funext i
  apply coord_injective
  change coord (M⁻¹ • vertex 0 M 6 i) = coord (vertex 0 1 6 i)
  rw [coord_smul,vertex,vertex,coord_pt,coord_pt,zero_add,zero_add,radial,radial,
    ← mul_assoc,Complex.ofReal_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')]

variable (s : SimplePolygon H) (t : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)

include s t u v

theorem with_hexagon (a : Regular H m L) (b : Regular G 6 M)
    (d : CommonDissection SimplePolygon H G k) :
    CommonDissection SimplePolygon
      (dilation M⁻¹ (inv_pos.mpr b.pos).ne' '' standard m L) hexagon k := by
  have h := replace_hosts (standard_image s u a) (hex_image t v b) d
  have law := dilation_scale M⁻¹ (inv_pos.mpr b.pos).ne'
  have e := dissection_transport _ _ _ (by have := b.pos; positivity) law law h
  rwa [dilate_hex b.pos] at e

theorem triangle_hexagon (a : Regular H 3 L) (b : Regular G 6 M)
    (d : CommonDissection SimplePolygon H G k) :
    ∃ x : ℝ, 0 < x ∧ x^2 = 6 ∧ CommonDissection SimplePolygon (triangle x) hexagon k := by
  have h := with_hexagon s t u v a b d
  rw [standard_three,dilation_triangle] at h
  have p := mul_pos (inv_pos.mpr b.pos) a.pos
  obtain ⟨hs,cv,r⟩ := triangle_regular p
  obtain ⟨gs,cu,w⟩ := hexagon_regular
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection hs gs cv cu h
  have area := D.area_eq r w
  push_cast at area
  rw [slope_three,slope_six,one_pow,mul_one,mul_comm 6] at area
  exact ⟨_,p,mul_left_cancel₀ (show Real.sqrt 3 ≠ 0 by positivity) area,h⟩

theorem square_hexagon (a : Regular H 4 L) (b : Regular G 6 M)
    (d : CommonDissection SimplePolygon H G k) :
    ∃ x : ℝ, 0 < x ∧ 2*x^2 = 3*Real.sqrt 3 ∧
      CommonDissection SimplePolygon (square x) hexagon k := by
  have h := with_hexagon s t u v a b d
  rw [standard_four a.pos.le,dilation_square _ _ a.pos (inv_pos.mpr b.pos)] at h
  have p := mul_pos (inv_pos.mpr b.pos) a.pos
  obtain ⟨hs,cv,r⟩ := square_regular p
  obtain ⟨gs,cu,w⟩ := hexagon_regular
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection hs gs cv cu h
  have area := D.area_eq r w
  have e : Aligned.slope (step 4) = 1 := by simp [Aligned.slope]
  rw [e,slope_six] at area
  push_cast at area
  exact ⟨_,p,by linarith,h⟩

end
end PolygonDissection.Research.RowGraph.RegularHull
