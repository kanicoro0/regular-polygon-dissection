import PolygonDissection.Research.RowGraph.CircleGap

/-! # Sharp width of an equilateral triangle in a square -/
namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

def Fits (a : ℝ) (v : Plane) := v.1^2 ≤ a^2 ∧ v.2^2 ≤ a^2

theorem fits (hx : x ∈ square a) (hy : y ∈ square a) : Fits a (diff x y) := by
  obtain ⟨r,s,t,u⟩ := hx
  obtain ⟨v,w,m,n⟩ := hy
  constructor <;> apply sq_le_sq' <;> simp only [diff] <;> linarith

theorem area_limit (eq : 2*a^2 = 3*Real.sqrt 3) : 4*a^2 < (2 + Real.sqrt 3)*3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- The three horizontal projections recover the squared length `t`. -/
theorem moment (u v : Plane) {t : ℝ} (ht : 0 < t)
    (p : dot u u = t) (q : dot v v = t) (r : dot (diff u v) (diff u v) = t) :
    u.1^2 + v.1^2 + (u.1-v.1)^2 = 3*t/2 := by
  have d : dot u v = t/2 := by
    dsimp [dot,diff] at *
    linarith
  have det : dot v v * u.1^2 + dot u u * v.1^2 - 2 * dot u v * u.1 * v.1 =
      dot u u * dot v v - (dot u v)^2 := by unfold dot;ring
  rw [p,q,d] at det
  apply (mul_right_inj' ht.ne').mp
  linarith only [det]

/-- The products of the three horizontal and vertical slacks
sum to zero at the critical width. No orientation choices enter. -/
theorem projection_identity (x y t : ℝ) (h : x^2 + y^2 + (x-y)^2 = 3*t/2) :
    let b := (2 + Real.sqrt 3)*t/4
    (b-x^2)*(b-y^2)*(b-(x-y)^2) +
    (x^2+b-t)*(y^2+b-t)*((x-y)^2+b-t) = 0 := by
  intro b
  have root : b^2 - t*b + t^2/16 = 0 := by
    unfold b
    linear_combination (t^2/16) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine Eq.trans (b := (2*b-t)*(b^2 - t*b + t^2/16)) ?_ (by rw [root,mul_zero])
  rw [show t = 2*(x^2 + y^2 + (x-y)^2)/3 by linarith]
  ring

/-- Sharp minimum width of a square containing an equilateral
triangle. Only bounds on its three difference vectors are used. -/
theorem triad {t : ℝ} (u v : Plane)
    (p : dot u u = t) (q : dot v v = t) (r : dot (diff u v) (diff u v) = t)
    (f : Fits a u) (g : Fits a v) (h : Fits a (diff u v)) :
    (2 + Real.sqrt 3)*t ≤ 4*a^2 := by
  by_contra! lt
  have ht : 0 < t := pos_of_mul_pos_right ((by positivity : 0 ≤ 4*a^2).trans_lt lt) (by positivity)
  let b := (2 + Real.sqrt 3)*t/4
  have gap (w : Plane) (e : dot w w = t) (m : Fits a w) :
      0 < b - w.1^2 ∧ 0 < w.1^2 + b - t := by
    dsimp only [dot] at e
    unfold b
    constructor <;> linarith [m.1,m.2]
  obtain ⟨x,X⟩ := gap _ p f
  obtain ⟨y,Y⟩ := gap _ q g
  obtain ⟨z,Z⟩ := gap _ r h
  exact (add_pos (mul_pos (mul_pos x y) z) (mul_pos (mul_pos X Y) Z)).ne'
    (projection_identity _ _ _ (moment _ _ ht p q r))

theorem equilateral_width {t : ℝ} (hx : x ∈ square a) (hy : y ∈ square a)
    (hz : z ∈ square a) (p : sqDist x z = t) (q : sqDist y z = t) (r : sqDist x y = t) :
    (2 + Real.sqrt 3)*t ≤ 4*a^2 := by
  rw [sq_dot] at p q r
  have sub : diff (diff x z) (diff y z) = diff x y := by
    ext <;> simp [diff]
  exact triad _ _ p q (by rwa [sub]) (fits hx hz) (fits hy hz) (by rw [sub];exact fits hx hy)

/-- Exact range of squared side lengths for an equilateral triangle
in a closed square. The value zero permits coincident vertices.
At the upper endpoint one vertex is a corner and the other two
can be placed on the two sides opposite that corner. -/
theorem equilateral_iff (a t : ℝ) :
    (∃ x ∈ square a, ∃ y ∈ square a, ∃ z ∈ square a,
      sqDist x z = t ∧ sqDist y z = t ∧ sqDist x y = t) ↔
      0 ≤ a ∧ 0 ≤ t ∧ (2 + Real.sqrt 3)*t ≤ 4*a^2 := by
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,p,q,r⟩
    exact ⟨hx.1.trans hx.2.1,by rw [← p]; unfold sqDist; positivity,equilateral_width hx hy hz p q r⟩
  rintro ⟨ha,ht,b⟩
  let s := Real.sqrt 3
  let w := Real.sqrt ((2+s)*t/4)
  let d := (2-s)*w
  have h : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have w2 : w^2 = (2+s)*t/4 := Real.sq_sqrt (by unfold s; positivity)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have wa : w ≤ a := by
    change (2+s)*t ≤ _ at b
    nlinarith
  have one : 0 ≤ s := Real.sqrt_nonneg _
  have hd : 0 ≤ d := mul_nonneg (by nlinarith : 0 ≤ 2-s) hw
  have da : d ≤ a := (mul_le_of_le_one_left hw (by nlinarith : 2-s ≤ 1)).trans wa
  have e : w^2+d^2 = t := by
    unfold d
    rw [mul_pow,w2]
    linear_combination ((s-2)*t/4) * h
  refine ⟨(w,d),⟨hw,wa,hd,da⟩,(d,w),⟨hd,da,hw,wa⟩,(0,0),⟨le_rfl,ha,le_rfl,ha⟩,?_,?_,?_⟩
  · simpa [sqDist] using e
  · simpa [sqDist,add_comm] using e
  dsimp [sqDist]
  unfold d at e ⊢
  linear_combination e + w^2*h

theorem fit_third (u v d : Plane) (p : dot u u = 3) (q : dot v v = 3)
    (r : dot (diff u v) (diff u v) = 3) (h : dot d d = 4)
    (t : 2*(u.1 + v.1) = 3*d.1) (f : Fits a d) : Fits a (diff u v) := by
  have m := moment u v (by norm_num) p q r
  have e := congrArg (fun x : ℝ => x^2) t
  have u₁ : (diff u v).1^2 = 3/4*d.2^2 := by
    dsimp only [diff,dot] at *
    linarith
  have u₂ : (diff u v).2^2 = 3/4*d.1^2 := by
    dsimp only [diff,dot] at *
    linarith
  exact ⟨by nlinarith [f.2],by nlinarith [f.1]⟩

/-- Four consecutive vertices of a unit hexagon. Their two short
diagonals have difference perpendicular to the diameter and shorter
than the diameter. They therefore give the same test as three rays. -/
theorem four_gap (lim : 4*a^2 < (2 + Real.sqrt 3)*3) (hx : x ∈ square a) (hy : y ∈ square a)
    (hz : z ∈ square a) (hw : w ∈ square a)
    (xy : sqDist y x = 1) (yz : sqDist z y = 1) (zw : sqDist w z = 1)
    (xz : sqDist z x = 3) (yw : sqDist w y = 3) (xw : sqDist w x = 4) : False := by
  have t : 2 * ((diff z x).1 + (diff w y).1) = 3 * (diff w x).1 := by
    have a : (x.1 - 2*y.1 + 2*z.1 - w.1)^2 + (x.2 - 2*y.2 + 2*z.2 - w.2)^2 = 0 := by
      unfold sqDist at *
      linear_combination 2*xy + 4*yz + 2*zw - 2*xz - 2*yw + xw
    dsimp [diff]
    linarith [sq_eq_zero_iff.mp (show (x.1 - 2*y.1 + 2*z.1 - w.1)^2 = 0 by
      linarith only [a,sq_nonneg (x.2 - 2*y.2 + 2*z.2 - w.2),sq_nonneg (x.1 - 2*y.1 + 2*z.1 - w.1)])]
  have r : dot (diff (diff z x) (diff w y)) (diff (diff z x) (diff w y)) = 3 := by
    dsimp only [diff,dot,sqDist] at *
    linear_combination xy - yz + zw + xz + yw - xw
  rw [sq_dot] at xz yw xw
  exact (not_le_of_gt lim) (triad _ _ xz yw r (fits hz hx) (fits hw hy)
    (fit_third _ _ _ xz yw r xw t (fits hw hx)))

end
end PolygonDissection.Research.RowGraph.SquareHex
