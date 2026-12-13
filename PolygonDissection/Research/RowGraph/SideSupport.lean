import PolygonDissection.Research.RowGraph.RegularFrame

/-! # A supporting line through adjacent roots on the unit circle

The two largest projections onto distinct radii have sum at most
one plus the cosine of a step. For adjacent radii the sum,
normalized to one, is the wall functional. Its expression in
the first frame also gives barycentric coordinates on the side.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}


theorem cos_le {k : ℕ} (lo : 1 ≤ k) (hi : k < n) :
    (step n ^ k).re ≤ (step n).re := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have le : (1:ℝ) ≤ k := by exact_mod_cast lo
  have upper : (k:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  rw [step_pow,step,re_rot,re_rot,← sub_nonpos,Real.cos_sub_cos]
  have h (t : ℝ) (pos : 0 ≤ t) (bound : t ≤ n) : 0 ≤ Real.sin (t / n * π) := by
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_left Real.pi_pos.le ((div_le_one hn).mpr bound))
  rw [show (2 * (k:ℝ) / n * π + 2 / n * π) / 2 = (k+1)/n*π by ring,
    show (2 * (k:ℝ) / n * π - 2 / n * π) / 2 = (k-1)/n*π by ring]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (h _ (by linarith) upper))
    (h _ (by linarith) (by linarith))

def normal (u z : ℂ) : ℝ := z.re + (1 - u.re) / u.im * z.im

theorem unit_re_lt {u : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im) : u.re < 1 := by
  nlinarith [unit_sum hu]

theorem normal_le {u z : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im)
    (hz : ‖z‖ = 1) (lt : z.re ≤ u.re) : normal u z ≤ 1 := by
  have le := lt.trans (unit_re_lt hu hs).le
  have p : 0 ≤ 1 - z.re := sub_nonneg.mpr le
  have q : 0 ≤ 1 - u.re := sub_nonneg.mpr (unit_re_lt hu hs).le
  have k : ((1 - z.re)*u.im)^2 - ((1-u.re)*z.im)^2 =
      2 * (1-u.re) * (1-z.re) * (u.re-z.re) := by
    linear_combination (1-z.re)^2 * unit_sum hu - (1-u.re)^2 * unit_sum hz
  have nn := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q) p)
    (sub_nonneg.mpr lt)
  rw [normal,div_mul_eq_mul_div,add_comm,← le_sub_iff_add_le,div_le_iff₀ hs]
  nlinarith only [nn,k,mul_nonneg p hs.le]

theorem normal_root (h : 3 ≤ n) {k : ℕ} (hk : k < n) :
    normal (step n) (step n ^ k) ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp [normal]
  exact normal_le (rot_norm _) (step_pos h) (unit_power _ _) (cos_le pos hk)

def wall (c a : ℂ) (i : Fin n) (p : Plane) := normal (step n) (frame c a i p)

theorem continuous_wall (c a : ℂ) (i : Fin n) : Continuous (wall c a i) := by
  unfold wall normal
  exact (Complex.continuous_re.comp (continuous_frame c a i)).add
    (continuous_const.mul (Complex.continuous_im.comp (continuous_frame c a i)))

theorem wall_affine (c a : ℂ) (i : Fin n) (p q : Plane)
    {r s : ℝ} (sum : r + s = 1) :
    wall c a i (r • p + s • q) = r * wall c a i p + s * wall c a i q := by
  unfold wall normal
  rw [frame_affine c a i p q sum]
  simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem wall_first (ha : a ≠ 0) (c : ℂ) (i : Fin n) :
    wall c a i (vertex c a n i) = 1 := by simp [wall,normal,frame_vertex ha]

theorem normal_self {u : ℂ} (hu : 0 < u.im) : normal u u = 1 := by
  rw [normal,div_mul_cancel₀ _ hu.ne',add_sub_cancel]

theorem wall_second (ha : a ≠ 0) (h : 3 ≤ n) (c : ℂ) (i : Fin n) :
    wall c a i (vertex c a n (ProblemStatement.next i)) = 1 := by
  rw [wall,frame_next_vertex ha]
  exact normal_self (step_pos h)

/-- At one vertex all the other radial projections are at most the
cosine of the first step. -/
theorem projected_vertex (ha : a ≠ 0) (c : ℂ) {i j : Fin n} (ne : i ≠ j) :
    (frame c a i (vertex c a n j)).re ≤ (step n).re := by
  obtain ⟨k,lt,e⟩ := frame_root ha c i j
  rw [e]
  refine cos_le ?_ lt
  by_contra! h
  rw [show k = 0 by omega,pow_zero] at e
  apply ne
  apply vertex_injective ha c
  apply coord_injective
  rw [frame_coord ha c i (vertex _ _ _ j),e,mul_one,vertex,coord_pt]

/-- For any two distinct radii of a regular polygon, the sum of
normalized projections of a point in its convex hull is at most
one plus the cosine of one step. The radii need not be adjacent. -/
theorem pair_support (ha : a ≠ 0) {i j : Fin n} (ne : i ≠ j)
    {p} (hp : p ∈ polygon c a n) :
    (frame c a i p).re + (frame c a j p).re ≤ 1 + (step n).re := by
  let S := {p | (frame c a i p).re + (frame c a j p).re ≤ 1 + (step n).re}
  have cv : Convex ℝ S := by
    intro x hx y hy r s hr hs e
    simp only [S,Set.mem_setOf_eq,frame_affine c a i x y e,frame_affine c a j x y e,
      Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at *
    linarith only [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs,
      congrArg (fun t => t * (1 + (step n).re)) e]
  apply convexHull_min ?_ cv hp
  rintro _ ⟨k,rfl⟩
  simp only [S,Set.mem_setOf_eq]
  rcases eq_or_ne i k with rfl|u
  · rw [frame_vertex ha,Complex.one_re]
    exact add_le_add le_rfl (projected_vertex ha c ne.symm)
  exact (add_le_add (projected_vertex ha c u)
    ((Complex.re_le_norm _).trans (frame_unit ha c j k).le)).trans_eq (add_comm ..)

theorem sum_frame_next (h : 3 ≤ n) (c a : ℂ) (i : Fin n) (p : Plane) :
    (frame c a i p).re + (frame c a (ProblemStatement.next i) p).re =
    (1 + (step n).re) * wall c a i p := by
  rw [wall,normal,frame_next,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  field_simp [(step_pos h).ne']
  linear_combination (frame c a i p).im * unit_sum (show ‖step n‖ = 1 from rot_norm _)

theorem wall_le (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) {p}
    (hp : p ∈ polygon c a n) : wall c a i p ≤ 1 := by
  have ne : i ≠ ProblemStatement.next i := by
    intro e
    have x := frame_next_vertex ha c i
    rw [← e,frame_vertex ha] at x
    exact (step_primitive (by omega : 0 < n)).ne_one (by omega) x.symm
  have s := pair_support ha ne hp
  rw [sum_frame_next h] at s
  have u : ‖step n‖ = 1 := rot_norm _
  have k := step_pos h
  have v : 0 < 1 + (step n).re := by nlinarith [unit_sum u]
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using s) v

/-- No base radius index, size or nondegeneracy hypotheses are needed. -/
theorem radial_distance {p} (hp : p ∈ polygon c a n) :
    ‖coord p - c‖ ≤ ‖a‖ := by
  let l : Plane →ₗ[ℝ] ℂ := ⟨⟨coord,coord_add⟩,fun r x => coord_smul r x⟩
  rw [← dist_eq_norm,← Metric.mem_closedBall]
  apply convexHull_min _ ((convex_closedBall c ‖a‖).linear_preimage l) hp
  rintro _ ⟨i,rfl⟩
  change coord (vertex c a n i) ∈ Metric.closedBall _ _
  rw [Metric.mem_closedBall,dist_eq_norm,vertex,coord_pt,add_sub_cancel_left,radial_norm]

theorem norm_le (ha : a ≠ 0) (i : Fin n) {p} (hp : p ∈ polygon c a n) :
    ‖frame c a i p‖ ≤ 1 := by
  rw [frame,norm_div,radial_norm]
  exact (div_le_one (norm_pos_iff.mpr ha)).mpr (radial_distance hp)

/-- A point on the circumcircle which belongs to the filled hull
must be one of the generating vertices. This is just extremality
in the strictly convex closed unit disk. -/
theorem on_unit_circle (ha : a ≠ 0) (i : Fin n) {p} (hp : p ∈ polygon c a n)
    (unit : ‖frame c a i p‖ = 1) : p ∈ Set.range (vertex c a n) := by
  refine extremePoints_convexHull_subset (show p ∈ Set.extremePoints ℝ (polygon c a n) from ⟨hp,?_⟩)
  intro x hx y hy xy
  have disk {q : Plane} (h : q ∈ polygon c a n) :
      frame c a i q ∈ Metric.closedBall (0:ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact norm_le ha i h
  by_cases e : frame c a i x = frame c a i y
  · have r : x = y := by
      apply coord_injective
      rw [frame_coord ha c i x,frame_coord ha c i y,e]
    rw [r,openSegment_same,Set.mem_singleton_iff] at xy
    exact ⟨r.trans xy.symm,xy.symm⟩
  obtain ⟨r,s,hr,hs,t,rfl⟩ := xy
  have inn := strictConvex_closedBall ℝ (0:ℂ) 1 (disk hx) (disk hy) e hr hs t
  rw [interior_closedBall _ one_ne_zero,Metric.mem_ball,dist_zero_right,← frame_affine c a i x y t] at inn
  exact False.elim (inn.ne unit)

end
end PolygonDissection.Research.RowGraph.RegularHull
