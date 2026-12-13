import PolygonDissection.TargetTriangleSides
import PolygonDissection.RigidRayAction

/-! Numerical exterior angles using clockwise boundary side progress.
Phase arithmetic uses the same DirectedAngle.turn as the VD weights.
No new angular notion and no full boundary rotation system. Draft. -/
namespace PolygonDissection.TargetExteriorAngles
open AffineSectorTransport GeometricSubdivision
open TargetCornerGeometry TargetCornerOwnership
open DirectedAngle RigidRayAction
open scoped Real
noncomputable section
local instance (p : Plane) : Decidable (TargetSideSupport.SquareCorner p) := Classical.propDecidable _

def cis (t : ℝ) : ℂ := ⟨Real.cos t,Real.sin t⟩

theorem cis_phase (t : ℝ) : (Complex.arg (cis t) : Real.Angle)=(t : Real.Angle) := by
  have h := Complex.arg_cos_add_sin_mul_I_coe_angle (t : Real.Angle)
  simp only [Real.Angle.cos_coe,Real.Angle.sin_coe] at h
  have he : cis t=(Real.cos t : ℂ)+(Real.sin t : ℂ)*Complex.I := by
    apply Complex.ext <;> simp only [cis,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,zero_add,add_zero]
  rw [he]
  exact h

theorem turn_of_phase (u v : ℂ) (s t a : ℝ)
    (hu : (Complex.arg u : Real.Angle)=(s : Real.Angle))
    (hv : (Complex.arg v : Real.Angle)=(t : Real.Angle))
    (ha : 0≤a ∧ a<2*Real.pi)
    (h : (t : Real.Angle)-(s : Real.Angle)=(a : Real.Angle)) :
    turn u v=a := by
  apply eq_of_phase (turn_range _ _) ha
  rwa [turn_coe,hu,hv]

theorem phase_scale (u : ℂ) (r : ℝ) (hr : 0<r) :
    (Complex.arg ((r:ℂ)*u) : Real.Angle)=Complex.arg u := by
  rw [Complex.arg_real_mul u hr]

/-- For an angle on the 30-degree grid the phase arithmetic is an
ordinary integer congruence. No numerical approximation of pi. -/
theorem grid_turn (u v : ℂ) (i j k l : ℤ)
    (hu : (Complex.arg u : Real.Angle)=((i:ℝ)*(Real.pi/6) : ℝ))
    (hv : (Complex.arg v : Real.Angle)=((j:ℝ)*(Real.pi/6) : ℝ))
    (hk : 0≤k ∧ k<12) (he : j-i=k+12*l) :
    turn u v=(k:ℝ)*(Real.pi/6) := by
  have hk0 : (0:ℝ)≤(k:ℝ) := by exact_mod_cast hk.1
  have hk12 : (k:ℝ)<12 := by exact_mod_cast hk.2
  apply turn_of_phase u v ((i:ℝ)*(Real.pi/6)) ((j:ℝ)*(Real.pi/6))
    ((k:ℝ)*(Real.pi/6)) hu hv
    ⟨mul_nonneg hk0 (by positivity),by
      have h := mul_lt_mul_of_pos_right hk12 (show 0<Real.pi/6 by positivity)
      linarith⟩
  rw [← Real.Angle.coe_sub,Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨l,?_⟩
  have he' : (j:ℝ)-(i:ℝ)=(k:ℝ)+12*(l:ℝ) := by exact_mod_cast he
  calc
    (j:ℝ)*(Real.pi/6)-(i:ℝ)*(Real.pi/6)-(k:ℝ)*(Real.pi/6) =
      ((j:ℝ)-(i:ℝ)-(k:ℝ))*(Real.pi/6) := by ring
    _ = _ := by rw [he']; ring

/-- Canonical directions of the exterior (clockwise) square traversal,
in the same units used by component demands. -/
theorem square_step_phase (p q : Plane)
    (h : TargetSideSupport.CWStep p q) :
    ((p.1=0 ∧ q.1=0 ∧ p.2<q.2) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((3:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((p.1=1 ∧ q.1=1 ∧ q.2<p.2) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((-3:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((p.2=0 ∧ q.2=0 ∧ q.1<p.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((6:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((p.2=1 ∧ q.2=1 ∧ p.1<q.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((0:ℝ)*(Real.pi/6) : ℝ)) := by
  rcases h with h|h|h|h
  · left
    refine ⟨h,?_⟩
    have he : displacement q p=((q.2-p.2:ℝ):ℂ)*cis (Real.pi/2) := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1,
          Real.cos_pi_div_two,Real.sin_pi_div_two]
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    congr 1
    ring
  · right; left
    refine ⟨h,?_⟩
    have he : displacement q p=((p.2-q.2:ℝ):ℂ)*cis (-(Real.pi/2)) := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1,
          Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two] <;> ring
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    congr 1
    ring
  · right; right; left
    refine ⟨h,?_⟩
    have he : displacement q p=((p.1-q.1:ℝ):ℂ)*cis Real.pi := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1,
          Real.cos_pi,Real.sin_pi] <;> ring
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    congr 1
    ring
  · right; right; right
    refine ⟨h,?_⟩
    have he : displacement q p=((q.1-p.1:ℝ):ℂ)*cis 0 := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1]
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    simp

/-- Canonical directions of the clockwise equilateral triangle.
On both sloping sides x strictly increases. -/
theorem triangle_step_phase (a : ℝ) (p q : Plane)
    (h : TargetTriangleSides.CWStep a p q) :
    ((p.2=0 ∧ q.2=0 ∧ q.1<p.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((6:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((TargetTriangleSides.leftSlack p=0 ∧ TargetTriangleSides.leftSlack q=0 ∧ p.1<q.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((2:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((TargetTriangleSides.rightSlack a p=0 ∧ TargetTriangleSides.rightSlack a q=0 ∧ p.1<q.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((-2:ℝ)*(Real.pi/6) : ℝ)) := by
  rcases h with h|h|h
  · left
    refine ⟨h,?_⟩
    have he : displacement q p=((p.1-q.1:ℝ):ℂ)*cis Real.pi := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1,
          Real.cos_pi,Real.sin_pi] <;> ring
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    congr 1
    ring
  · right; left
    refine ⟨h,?_⟩
    have hp : p.2=Real.sqrt 3*p.1 := by
      have he := h.1
      unfold TargetTriangleSides.leftSlack at he
      linarith
    have hq : q.2=Real.sqrt 3*q.1 := by
      have he := h.2.1
      unfold TargetTriangleSides.leftSlack at he
      linarith
    have he : displacement q p=((2*(q.1-p.1):ℝ):ℂ)*cis (Real.pi/3) := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,hp,hq,
          Real.cos_pi_div_three,Real.sin_pi_div_three] <;> ring
    rw [he,phase_scale _ _ (mul_pos (by norm_num) (sub_pos.mpr h.2.2)),cis_phase]
    congr 1
    ring
  · right; right
    refine ⟨h,?_⟩
    have hp : p.2=Real.sqrt 3*(a-p.1) := by
      have he := h.1
      unfold TargetTriangleSides.rightSlack at he
      linarith
    have hq : q.2=Real.sqrt 3*(a-q.1) := by
      have he := h.2.1
      unfold TargetTriangleSides.rightSlack at he
      linarith
    have he : displacement q p=((2*(q.1-p.1):ℝ):ℂ)*cis (-(Real.pi/3)) := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,hp,hq,
          Real.cos_neg,Real.sin_neg,Real.cos_pi_div_three,Real.sin_pi_div_three] <;> ring
    rw [he,phase_scale _ _ (mul_pos (by norm_num) (sub_pos.mpr h.2.2)),cis_phase]
    congr 1
    ring

/-- Reversing an incoming boundary vector adds six 30-degree units. -/
theorem reverse_phase (p q : Plane) (i : ℤ) (hne : p≠q)
    (h : (Complex.arg (displacement q p) : Real.Angle)=((i:ℝ)*(Real.pi/6) : ℝ)) :
    (Complex.arg (displacement p q) : Real.Angle)=(((i+6:ℤ):ℝ)*(Real.pi/6) : ℝ) := by
  have hne' : displacement q p≠0 := by
    intro h
    apply hne
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    apply Prod.ext
    · change q.1-p.1=0 at hx
      linarith
    · change q.2-p.2=0 at hy
      linarith
  have he : displacement p q= -displacement q p := by
    apply Complex.ext <;> simp [displacement] <;> ring
  rw [he,Complex.arg_neg_coe_angle hne',h,← Real.Angle.coe_add]
  congr 1
  push_cast
  ring

/-- The actual exterior sector is between the outgoing ray and the
reverse incoming ray. If both side phases are supplied, it suffices
to know their clockwise transition modulo the grid. -/
theorem exterior_grid_angle (p a b : Plane) (i j k l : ℤ)
    (ha : a≠p)
    (hi : (Complex.arg (displacement p a) : Real.Angle)=((i:ℝ)*(Real.pi/6) : ℝ))
    (hj : (Complex.arg (displacement b p) : Real.Angle)=((j:ℝ)*(Real.pi/6) : ℝ))
    (hk : 0≤k ∧ k<12) (hij : i+6-j=k+12*l) :
    turn (displacement b p) (displacement a p)=(k:ℝ)*(Real.pi/6) :=
  grid_turn _ _ j (i+6) k l hj (reverse_phase a p i ha hi) hk hij


/-- The two actual adjacent clockwise boundary cells give the exterior
angle of the square: 9 grid units at a true target corner and 6 on
an ordinary side. The corner is identified geometrically, not by
a presumed cyclic index. -/
theorem square_exterior (a p b : Plane)
    (ha : a∈ProblemStatement.square 1)
    (hp : p∈ProblemStatement.square 1)
    (hb : b∈ProblemStatement.square 1)
    (hne : a≠p)
    (hi : TargetSideSupport.CWStep a p)
    (hj : TargetSideSupport.CWStep p b) :
    turn (displacement b p) (displacement a p) =
      (if TargetSideSupport.SquareCorner p then 9 else 6)*(Real.pi/6) := by
  classical
  have h1 := square_step_phase a p hi
  have h2 := square_step_phase p b hj
  change 0≤a.1 ∧ a.1≤1 ∧ 0≤a.2 ∧ a.2≤1 at ha
  change 0≤p.1 ∧ p.1≤1 ∧ 0≤p.2 ∧ p.2≤1 at hp
  change 0≤b.1 ∧ b.1≤1 ∧ 0≤b.2 ∧ b.2≤1 at hb
  rcases h1 with h|h|h|h <;> rcases h2 with k|k|k|k
  · have hn : ¬ TargetSideSupport.SquareCorner p := by
      intro hc
      rcases hc.2 with hc|hc <;> linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (3) (3) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hc : TargetSideSupport.SquareCorner p :=
      ⟨Or.inl h.1.2.1,Or.inr k.1.1⟩
    rw [if_pos hc]
    have hh := exterior_grid_angle p a b (3) (0) 9 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hn : ¬ TargetSideSupport.SquareCorner p := by
      intro hc
      rcases hc.2 with hc|hc <;> linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (-3) (-3) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc : TargetSideSupport.SquareCorner p :=
      ⟨Or.inr h.1.2.1,Or.inl k.1.1⟩
    rw [if_pos hc]
    have hh := exterior_grid_angle p a b (-3) (6) 9 (-1) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hc : TargetSideSupport.SquareCorner p :=
      ⟨Or.inl k.1.1,Or.inl h.1.2.1⟩
    rw [if_pos hc]
    have hh := exterior_grid_angle p a b (6) (3) 9 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hn : ¬ TargetSideSupport.SquareCorner p := by
      intro hc
      rcases hc.1 with hc|hc <;> linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (6) (6) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hc : TargetSideSupport.SquareCorner p :=
      ⟨Or.inr k.1.1,Or.inr h.1.2.1⟩
    rw [if_pos hc]
    have hh := exterior_grid_angle p a b (0) (-3) 9 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hn : ¬ TargetSideSupport.SquareCorner p := by
      intro hc
      rcases hc.1 with hc|hc <;> linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (0) (0) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh

/-- The triangle's three target vertices, with the exact existing
corner numbering. -/
theorem triangle_corner_iff (a : ℝ) (p : Plane) :
    (∃ i : Fin 3, p=corner a i) ↔
      p=(0,0) ∨ p=(a,0) ∨ p=(a/2,height a) := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> simp [corner,height] at hi ⊢ <;> tauto
  · rintro (h|h|h)
    · exact ⟨0,by simpa [corner] using h⟩
    · exact ⟨1,by simpa [corner] using h⟩
    · exact ⟨2,by simpa [corner,height] using h⟩

theorem left_bounds (a : ℝ) (ha : 0<a) (p : Plane)
    (hp : p∈ProblemStatement.triangle a) (h : TargetTriangleSides.leftSlack p=0) :
    0≤p.1 ∧ p.1≤a/2 := by
  have hmem := (TargetTriangleSides.mem_iff_slacks a ha p).mp hp
  have hk : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  unfold TargetTriangleSides.leftSlack at h
  unfold TargetTriangleSides.rightSlack at hmem
  refine ⟨(triangle_bounds ha hp).1,?_⟩
  by_contra! hn
  have hneg : Real.sqrt 3*(a-2*p.1)<0 := mul_neg_of_pos_of_neg hk (by linarith)
  nlinarith [hmem.2.2,hneg]

theorem right_bounds (a : ℝ) (ha : 0<a) (p : Plane)
    (hp : p∈ProblemStatement.triangle a) (h : TargetTriangleSides.rightSlack a p=0) :
    a/2≤p.1 ∧ p.1≤a := by
  have hmem := (TargetTriangleSides.mem_iff_slacks a ha p).mp hp
  have hk : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  unfold TargetTriangleSides.rightSlack at h
  unfold TargetTriangleSides.leftSlack at hmem
  refine ⟨?_,(triangle_bounds ha hp).2.1⟩
  by_contra! hn
  have hneg : Real.sqrt 3*(2*p.1-a)<0 := mul_neg_of_pos_of_neg hk (by linarith)
  nlinarith [hmem.2.1,hneg]

theorem base_left_point (p : Plane) (hy : p.2=0)
    (hl : TargetTriangleSides.leftSlack p=0) : p=(0,0) := by
  unfold TargetTriangleSides.leftSlack at hl
  rw [hy,sub_zero] at hl
  have hk : Real.sqrt 3≠0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne'
  exact Prod.ext ((mul_eq_zero.mp hl).resolve_left hk) hy

theorem base_right_point (a : ℝ) (p : Plane) (hy : p.2=0)
    (hr : TargetTriangleSides.rightSlack a p=0) : p=(a,0) := by
  unfold TargetTriangleSides.rightSlack at hr
  rw [hy,sub_zero] at hr
  have hk : Real.sqrt 3≠0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne'
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hk)).symm hy

theorem left_right_point (a : ℝ) (p : Plane)
    (hl : TargetTriangleSides.leftSlack p=0)
    (hr : TargetTriangleSides.rightSlack a p=0) : p=(a/2,height a) := by
  unfold TargetTriangleSides.leftSlack at hl
  unfold TargetTriangleSides.rightSlack at hr
  have hk : Real.sqrt 3≠0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne'
  have he : Real.sqrt 3*(2*p.1-a)=0 := by nlinarith only [hl,hr]
  have hx : 2*p.1-a=0 := (mul_eq_zero.mp he).resolve_left hk
  have hx' : p.1=a/2 := by linarith
  apply Prod.ext
  · exact hx'
  · unfold height
    rw [hx'] at hl
    linarith

/-- At an actual triangle target corner the exterior sector is 10
units; at a side point it is 6. Both directions are supplied by the
same exterior face, not independent angular witnesses. -/
theorem triangle_exterior (s : ℝ) (hs : 0<s) (a p b : Plane)
    (ha : a∈ProblemStatement.triangle s) (hp : p∈ProblemStatement.triangle s)
    (hb : b∈ProblemStatement.triangle s) (hne : a≠p)
    (hi : TargetTriangleSides.CWStep s a p)
    (hj : TargetTriangleSides.CWStep s p b) :
    turn (displacement b p) (displacement a p) =
      (if (∃ i : Fin 3, p=corner s i) then 10 else 6)*(Real.pi/6) := by
  classical
  have h1 := triangle_step_phase s a p hi
  have h2 := triangle_step_phase s p b hj
  have ha' := triangle_bounds hs ha
  have hb' := triangle_bounds hs hb
  rcases h1 with h|h|h <;> rcases h2 with k|k|k
  · have hn : ¬ ∃ i : Fin 3, p=corner s i := by
      intro hc
      rcases (triangle_corner_iff s p).mp hc with hc|hc|hc
      · have hx := congrArg Prod.fst hc
        dsimp at hx
        linarith [k.1.2.2,hb'.1]
      · have hx := congrArg Prod.fst hc
        dsimp at hx
        linarith [h.1.2.2,ha'.2.1]
      · have hy := congrArg Prod.snd hc
        dsimp at hy
        have hh := height_pos hs
        linarith [h.1.2.1]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (6) (6) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := base_left_point p h.1.2.1 k.1.1
    have hm : ∃ i : Fin 3, p=corner s i :=
      ⟨0,by simpa [corner,height] using hc⟩
    rw [if_pos hm]
    have hh := exterior_grid_angle p a b (6) (2) 10 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := base_right_point s p h.1.2.1 k.1.1
    have hx := congrArg Prod.fst hc
    dsimp at hx
    exfalso
    linarith [ha'.2.1,h.1.2.2]
  · have hc := base_left_point p k.1.1 h.1.2.1
    have hx := congrArg Prod.fst hc
    dsimp at hx
    exfalso
    linarith [ha'.1,h.1.2.2]
  · have hA := left_bounds s hs a ha h.1.1
    have hB := left_bounds s hs b hb k.1.2.1
    have hn : ¬ ∃ i : Fin 3, p=corner s i := by
      intro hc
      rcases (triangle_corner_iff s p).mp hc with hc|hc|hc <;>
        have hx := congrArg Prod.fst hc <;>
        dsimp at hx <;> linarith [hs,hA.1,hA.2,hB.1,hB.2,h.1.2.2,k.1.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (2) (2) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := left_right_point s p h.1.2.1 k.1.1
    have hm : ∃ i : Fin 3, p=corner s i :=
      ⟨2,by simpa [corner,height] using hc⟩
    rw [if_pos hm]
    have hh := exterior_grid_angle p a b (2) (-2) 10 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := base_right_point s p k.1.1 h.1.2.1
    have hm : ∃ i : Fin 3, p=corner s i :=
      ⟨1,by simpa [corner,height] using hc⟩
    rw [if_pos hm]
    have hh := exterior_grid_angle p a b (-2) (6) 10 (-1) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := left_right_point s p k.1.1 h.1.2.1
    have hx := congrArg Prod.fst hc
    dsimp at hx
    have hA := right_bounds s hs a ha h.1.1
    exfalso
    linarith [hA.1,h.1.2.2]
  · have hA := right_bounds s hs a ha h.1.1
    have hB := right_bounds s hs b hb k.1.2.1
    have hn : ¬ ∃ i : Fin 3, p=corner s i := by
      intro hc
      rcases (triangle_corner_iff s p).mp hc with hc|hc|hc <;>
        have hx := congrArg Prod.fst hc <;>
        dsimp at hx <;> linarith [hs,hA.1,hA.2,hB.1,hB.2,h.1.2.2,k.1.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (-2) (-2) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh

end
end PolygonDissection.TargetExteriorAngles
