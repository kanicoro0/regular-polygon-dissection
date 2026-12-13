import PolygonDissection.TargetAcuteCone
import PolygonDissection.CellKernelCornerBridge

/-! Endpoint obstruction without normalizing the side vectors.
The local germ is the checked unique_owner_germ of the actual piece.
Draft pending target build and audit. -/
namespace PolygonDissection.TargetDiagonalEndpoint
open Set
open ProblemStatement TargetCornerOwnership TargetCornerGeometry TargetAcuteCone
open GeometricSubdivision
noncomputable section

/-- Squared-distance preservation also transports all affine
combinations of displacement vectors. No separate linear part of a
rigid motion is assumed. -/
theorem rigid_combo (f : RigidMotion) (p q r z : Plane) (u w : ℝ)
    (h : diff p z=combo (diff q z) (diff r z) u w) :
    diff (f.toEquiv p) (f.toEquiv z) =
      combo (diff (f.toEquiv q) (f.toEquiv z))
        (diff (f.toEquiv r) (f.toEquiv z)) u w := by
  let x := diff (f.toEquiv p) (f.toEquiv z)
  let e := diff (f.toEquiv q) (f.toEquiv z)
  let g := diff (f.toEquiv r) (f.toEquiv z)
  have hn : dot x x-2*u*dot x e-2*w*dot x g+
      u^2*dot e e+2*u*w*dot e g+w^2*dot g g=0 := by
    dsimp [x,e,g]
    simp only [rigid_dot]
    rw [h]
    unfold dot combo
    ring
  have hs : (x.1-(u*e.1+w*g.1))^2+(x.2-(u*e.2+w*g.2))^2=0 := by
    calc
      _ = dot x x-2*u*dot x e-2*w*dot x g+
          u^2*dot e e+2*u*w*dot e g+w^2*dot g g := by unfold dot; ring
      _ = 0 := hn
  have h₁ : (x.1-(u*e.1+w*g.1))^2=0 := by
    nlinarith [sq_nonneg (x.2-(u*e.2+w*g.2))]
  have h₂ : (x.2-(u*e.2+w*g.2))^2=0 := by
    nlinarith [sq_nonneg (x.1-(u*e.1+w*g.1))]
  apply Prod.ext
  · exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa [pow_two] using h₁))
  · exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa [pow_two] using h₂))

/-- The numerical comparison needed by the unnormalized obstruction.
It is weaker than the exact squared side identity and is rational. -/
theorem normalized_side_upper : unitAreaSide^2 < 22/9 := by
  have h3 : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3sq : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  have hs : 18/11 < Real.sqrt 3 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤18/11+Real.sqrt 3 by linarith)]
  have hr : 0<Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.2 h3
  have hprod : unitAreaSide^2*Real.sqrt 3=4 := by
    rw [← Real.sq_sqrt h3.le,← mul_pow]
    have h : unitAreaSide*Real.sqrt (Real.sqrt 3)=2 := by
      unfold unitAreaSide
      exact div_mul_cancel₀ _ hr.ne'
    rw [h]
    norm_num
  by_contra! hn
  have hle := mul_le_mul_of_nonneg_right hn h3.le
  rw [hprod] at hle
  linarith

/-- With the original length scale k, w=e+f and d=e-f satisfy
norm(w)^2=3k, norm(d)^2=k, dot(w,d)=0. The required projection
bound contradicts k<22/9. No unit-vector divisions or quartic root. -/
theorem scalar_obstruction (k x y u v : ℝ)
    (hk : 0<k) (hklt : k<22/9)
    (hx : 0≤x) (hy : 0≤y)
    (hw : x^2+y^2=3*k) (hd : u^2+v^2=k)
    (ho : x*u+y*v=0) (hu : u^2≤x^2) (hv : v^2≤y^2)
    (hb : x+y≤3*k/2) : False := by
  have h₁ : 3*u^2=y^2 := by
    have he : k*(3*u^2-y^2)=0 := by
      calc
        _ = (x^2+y^2)*u^2-y^2*(u^2+v^2) := by rw [hw,hd]; ring
        _ = (x*u+y*v)*(x*u-y*v) := by ring
        _ = 0 := by rw [ho,zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk.ne')
  have h₂ : 3*v^2=x^2 := by
    have he : k*(3*v^2-x^2)=0 := by
      calc
        _ = (x^2+y^2)*v^2-x^2*(u^2+v^2) := by rw [hw,hd]; ring
        _ = (x*u+y*v)*(y*v-x*u) := by ring
        _ = 0 := by rw [ho,zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk.ne')
  have hx2 : 3*k/4≤x^2 := by linarith
  have hy2 : 3*k/4≤y^2 := by linarith
  have hp : 27*k^2/16≤(x*y)^2 := by
    have hm := congrArg (fun z : ℝ => k*z) hw
    nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy2)]
  have hxy : 5*k/4≤x*y := by
    by_contra! hn
    have h0 := mul_nonneg hx hy
    have hbad := mul_pos (sub_pos.mpr hn) (show 0<5*k/4+x*y by linarith)
    nlinarith
  have hsum : 11*k/2≤(x+y)^2 := by nlinarith
  have hs : (x+y)^2≤(3*k/2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb)
      (show 0≤3*k/2+(x+y) by linarith)]
  have hbad := mul_pos hk (sub_pos.mpr hklt)
  nlinarith [hsum.trans hs,hbad]

/-- A short point of either actual side belongs to the uniquely owned
piece. Only the open germ is used; the full side need not belong. -/
theorem short_side {a : ℝ} (z q : Plane)
    (hz : z∈triangle a) (hq : q∈triangle a)
    (P U : Set Plane) (hU : IsOpen U) (hzU : z∈U)
    (hgerm : ∀ x∈U, x∈triangle a → x∈P) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ edgePoint z q t∈P := by
  have hc : Continuous (fun t : ℝ => edgePoint z q t) := by
    unfold edgePoint
    fun_prop
  have hopen : IsOpen ((fun t : ℝ => edgePoint z q t) ⁻¹' U) := hU.preimage hc
  have hzero : (0:ℝ) ∈ ((fun t : ℝ => edgePoint z q t) ⁻¹' U) := by
    simpa [edgePoint] using hzU
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let t := min (ε/2) (1/2)
  have ht : 0<t := lt_min (by linarith) (by norm_num)
  have htl : t≤1 := (min_le_right _ _).trans (by norm_num)
  have htε : t<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htu : edgePoint z q t∈U := hball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact htε)
  have he : edgePoint z q t=(1-t) • z+t • q := by
    apply Prod.ext <;> dsimp [edgePoint] <;> ring
  have htr : edgePoint z q t∈triangle a := by
    rw [he]
    exact (convex_convexHull ℝ _) hz hq (sub_nonneg.mpr htl) ht.le (by ring)
  exact ⟨t,ht,htl,hgerm _ htu htr⟩

/-- Positive short rays in the piece force the full transformed side
directions into the positive quadrant if the corner maps to (0,0). -/
theorem side_nonnegative {a : ℝ} (z q : Plane)
    (hz : z∈triangle a) (hq : q∈triangle a)
    (P U : Set Plane) (f : RigidMotion)
    (hU : IsOpen U) (hzU : z∈U)
    (hgerm : ∀ x∈U, x∈triangle a → x∈P)
    (hfit : f.toEquiv '' P⊆square 1)
    (h0 : f.toEquiv z=(0,0)) :
    0≤(diff (f.toEquiv q) (f.toEquiv z)).1 ∧
    0≤(diff (f.toEquiv q) (f.toEquiv z)).2 := by
  obtain ⟨t,ht,_,hp⟩ := short_side z q hz hq P U hU hzU hgerm
  have he : diff (edgePoint z q t) z=combo (diff q z) (diff z z) t 0 := by
    apply Prod.ext <;> unfold diff combo edgePoint <;> ring
  have hf := rigid_combo f _ q z z t 0 he
  have hm := hfit ⟨_,hp,rfl⟩
  change 0≤(f.toEquiv (edgePoint z q t)).1 ∧
    (f.toEquiv (edgePoint z q t)).1≤1 ∧
    0≤(f.toEquiv (edgePoint z q t)).2 ∧
    (f.toEquiv (edgePoint z q t)).2≤1 at hm
  have hx := congrArg Prod.fst hf
  have hy := congrArg Prod.snd hf
  simp only [diff,combo,h0,Prod.fst,Prod.snd,sub_zero,sub_self,mul_zero,add_zero] at hx hy ⊢
  constructor
  · by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg ht hn,hm.1]
  · by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg ht hn,hm.2.2.1]

set_option maxHeartbeats 2000000 in
/-- Exclude the exceptional endpoint case using the same actual germ
and cone coefficients. No angles or direction sort enter this proof. -/
theorem endpoint_zero_impossible (P U : Set Plane) (i : Fin 3)
    (f : RigidMotion) (hP : P⊆triangle unitAreaSide)
    (hfit : f.toEquiv '' P⊆square 1) (hU : IsOpen U)
    (hzU : corner unitAreaSide i∈U)
    (hgerm : ∀ x∈U, x∈triangle unitAreaSide → x∈P)
    (h0 : f.toEquiv (corner unitAreaSide i)=(0,0))
    (h1 : (1,1)∈f.toEquiv '' P) : False := by
  let a := unitAreaSide
  let z := corner a i
  let p := corner a (i+1)
  let q := corner a (i+2)
  let e := diff (f.toEquiv p) (f.toEquiv z)
  let g := diff (f.toEquiv q) (f.toEquiv z)
  let k := a^2
  have hk : 0<k := lt_trans (by norm_num) normalized_side_sq_gt_two
  have hklt : k<22/9 := normalized_side_upper
  have hd := corner_directions a i
  change dot (diff p z) (diff p z)=k ∧ dot (diff q z) (diff q z)=k ∧
    2*dot (diff p z) (diff q z)=k at hd
  have he : dot e e=k := (rigid_dot f p p z).trans hd.1
  have hg : dot g g=k := (rigid_dot f q q z).trans hd.2.1
  have heg : 2*dot e g=k := by
    change 2*dot (diff (f.toEquiv p) (f.toEquiv z)) (diff (f.toEquiv q) (f.toEquiv z))=k
    rw [rigid_dot]
    exact hd.2.2
  have hne : 0≤e.1 ∧ 0≤e.2 :=
    side_nonnegative z p (corner_mem a i) (corner_mem a (i+1))
      P U f hU hzU hgerm hfit h0
  have hng : 0≤g.1 ∧ 0≤g.2 :=
    side_nonnegative z q (corner_mem a i) (corner_mem a (i+2))
      P U f hU hzU hgerm hfit h0
  obtain ⟨x,hx,hfx⟩ := h1
  obtain ⟨r,s,hr,hs,hrs,hcone⟩ := corner_cone a i (hP hx)
  have hcomb : diff (f.toEquiv x) (f.toEquiv z)=combo e g r s :=
    rigid_combo f x p q z r s hcone
  have hone : (1,1)=combo e g r s := by
    change diff (f.toEquiv x) (f.toEquiv (corner a i))=_ at hcomb
    rw [hfx,h0] at hcomb
    simpa [diff] using hcomb
  have hbound : (e.1+g.1)+(e.2+g.2)≤3*k/2 := by
    have hproj : (e.1+g.1)+(e.2+g.2)=(3*k/2)*(r+s) := by
      calc
        _ = dot (combo e g 1 1) (1,1) := by unfold dot combo; ring
        _ = dot (combo e g 1 1) (combo e g r s) := congrArg (dot (combo e g 1 1)) hone
        _ = r*dot e e+s*dot g g+(r+s)*dot e g := by unfold dot combo; ring
        _ = _ := by
          rw [he,hg]
          nlinarith [congrArg (fun t : ℝ => (r+s)*t) heg]
    rw [hproj]
    simpa using mul_le_mul_of_nonneg_left hrs (show 0≤3*k/2 by positivity)
  apply scalar_obstruction k (e.1+g.1) (e.2+g.2) (e.1-g.1) (e.2-g.2)
    hk hklt (add_nonneg hne.1 hng.1) (add_nonneg hne.2 hng.2)
  · unfold dot at he hg heg
    nlinarith
  · unfold dot at he hg heg
    nlinarith
  · unfold dot at he hg
    nlinarith
  · nlinarith [mul_nonneg hne.1 hng.1]
  · nlinarith [mul_nonneg hne.2 hng.2]
  · exact hbound

end
end PolygonDissection.TargetDiagonalEndpoint
