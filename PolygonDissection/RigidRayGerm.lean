import PolygonDissection.RigidRayAction
import PolygonDissection.CellAngleArc

/-! Interior-side information distinguishes the two incident rays
under a rigid motion. The homeomorphism is the existing
scaleHomeomorph of the same rigid map; no second motion is chosen.
Draft pending verification. -/
namespace PolygonDissection.RigidRayGerm
open Set ProblemStatement CellOrientation GeometricSubdivision
open AffineSectorTransport (det)
open TargetAcuteCone TargetDiagonalEndpoint RigidRayAction
open scoped ComplexConjugate
noncomputable section

/-- The signed line test is preserved for a rotation, reversed for
a reflection. This uses the same displacement action for all rays. -/
theorem signedLine_action (f : RigidMotion) (p : Plane) (q : ℂ) (hq : ‖q‖=1)
    (reflect : Bool)
    (ha : ∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p) =
      q*(if reflect then conj (displacement x p) else displacement x p))
    (a z : Plane) :
    signedLine (f.toEquiv p) (f.toEquiv a) (f.toEquiv z) =
      (if reflect then -1 else 1)*signedLine p a z := by
  have hq' := Complex.sq_norm q
  rw [hq,Complex.normSq_apply] at hq'
  have hunit : q.re*q.re+q.im*q.im=1 := by linarith
  have ax := congrArg Complex.re (ha a)
  have ay := congrArg Complex.im (ha a)
  have zx := congrArg Complex.re (ha z)
  have zy := congrArg Complex.im (ha z)
  cases reflect
  · simp only [Bool.false_eq_true,if_false,displacement,Complex.mul_re,
      Complex.mul_im] at ax ay zx zy
    unfold signedLine det
    dsimp only
    rw [ax,ay,zx,zy]
    calc
      _ = (q.re*q.re+q.im*q.im)*
          ((a.1-p.1)*(z.2-p.2)-(a.2-p.2)*(z.1-p.1)) := by ring
      _ = _ := by rw [hunit]; norm_num
  · simp only [if_true,displacement,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im] at ax ay zx zy
    unfold signedLine det
    dsimp only
    rw [ax,ay,zx,zy]
    calc
      _ = -(q.re*q.re+q.im*q.im)*
          ((a.1-p.1)*(z.2-p.2)-(a.2-p.2)*(z.1-p.1)) := by ring
      _ = _ := by rw [hunit]; norm_num

theorem edgePoint_image (f : RigidMotion) (a b : Plane) (t : ℝ) :
    f.toEquiv (edgePoint a b t)=edgePoint (f.toEquiv a) (f.toEquiv b) t := by
  have h := rigid_combo f (edgePoint a b t) b b a t 0 (by
    apply Prod.ext <;> dsimp [diff,combo,edgePoint] <;> ring)
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> dsimp [diff,combo,edgePoint] at * <;> linarith

/-- Map a germ by the actual rigid homeomorphism. The Boolean is
XORed with reflection; reflection does not preserve the left bit. -/
theorem sideAt_image (H : Plane ≃ₜ Plane) (P : Set Plane) (a b p : Plane)
    (l reflect : Bool)
    (hline : ∀ z, signedLine (H a) (H b) (H z) =
      (if reflect then -1 else 1)*signedLine a b z)
    (h : SideAt P a b p l) :
    SideAt (H '' P) (H a) (H b) (H p) (Bool.xor l reflect) := by
  obtain ⟨U,hU,hp,hs⟩ := h
  refine ⟨H '' U,H.isOpenMap _ hU,⟨p,hp,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [← H.image_interior,H.injective.mem_set_image,hline]
  cases l <;> cases reflect <;> simp only [Bool.xor,false_and,true_and,
    Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true,
    one_mul,neg_one_mul,neg_pos,neg_lt_zero] <;> exact hs z hz

/-- Two positive radial representatives of one ray have the same
interior-side bit, even if their far endpoints are different. This
uses the existing sideAt_unique on a common strict parameter. -/
theorem same_ray_side_unique (P : Set Plane) (a b c : Plane)
    (hab : a≠b) (k : ℝ) (hk : 0<k)
    (hx : c.1-a.1=k*(b.1-a.1))
    (hy : c.2-a.2=k*(b.2-a.2))
    (l m : Bool)
    (hl : ∀ t : ℝ, 0<t → t<1 → SideAt P a b (edgePoint a b t) l)
    (hm : ∀ t : ℝ, 0<t → t<1 → SideAt P a c (edgePoint a c t) m) :
    l=m := by
  let t := min k 1/2
  have ht : 0<t := half_pos (lt_min hk zero_lt_one)
  have ht1 : t<1 := by
    have h := min_le_right k (1:ℝ)
    dsimp [t]; linarith
  have htk : t<k := by
    have h := min_le_left k (1:ℝ)
    dsimp [t]; linarith
  have hw : 0<t/k := div_pos ht hk
  have hw1 : t/k<1 := (div_lt_one hk).mpr htk
  have hc : edgePoint a c (t/k)=edgePoint a b t := by
    have he : t/k*k=t := div_mul_cancel₀ t hk.ne'
    apply Prod.ext
    · change a.1+t/k*(c.1-a.1)=a.1+t*(b.1-a.1)
      rw [hx,← mul_assoc,he]
    · change a.2+t/k*(c.2-a.2)=a.2+t*(b.2-a.2)
      rw [hy,← mul_assoc,he]
  have hline (z : Plane) : signedLine a c z=k*signedLine a b z := by
    unfold signedLine det
    dsimp only
    rw [hx,hy]; ring
  obtain ⟨U,hU,hp,hs⟩ := hm _ hw hw1
  rw [hc] at hp
  have hg : SideAt P a b (edgePoint a b t) m := by
    refine ⟨U,hU,hp,?_⟩
    intro z hz
    have he := hs z hz
    rw [hline] at he
    cases m
    · exact he.trans (mul_neg_iff_pos_left hk)
    · exact he.trans (mul_pos_iff_of_pos_left hk)
  exact sideAt_unique P a b t hab l m (hl _ ht ht1) hg

/-- A mapped ray is assigned to the correct target ray by the germ
bit, not by an independent corner-order or angle assumption. -/
theorem match_by_side (P : Set Plane) (a b u v : Plane) (hab : a≠b)
    (l : Bool)
    (hb : ∀ t : ℝ, 0<t → t<1 → SideAt P a b (edgePoint a b t) l)
    (hu : ∀ t : ℝ, 0<t → t<1 → SideAt P a u (edgePoint a u t) true)
    (hv : ∀ t : ℝ, 0<t → t<1 → SideAt P a v (edgePoint a v t) false)
    (h : ∃ c : Plane, (c=u ∨ c=v) ∧ ∃ k : ℝ, 0<k ∧
      c.1-a.1=k*(b.1-a.1) ∧ c.2-a.2=k*(b.2-a.2)) :
    ∃ k : ℝ, 0<k ∧
      displacement (if l then u else v) a=(k:ℂ)*displacement b a := by
  obtain ⟨c,hc,k,hk,hx,hy⟩ := h
  rcases hc with hc|hc
  · subst c
    have he := same_ray_side_unique P a b u hab k hk hx hy l true hb hu
    subst l
    refine ⟨k,hk,?_⟩
    apply Complex.ext
    · simpa [displacement,Complex.mul_re] using hx
    · simpa [displacement,Complex.mul_im] using hy
  · subst c
    have he := same_ray_side_unique P a b v hab k hk hx hy l false hb hv
    subst l
    refine ⟨k,hk,?_⟩
    apply Complex.ext
    · simpa [displacement,Complex.mul_re] using hx
    · simpa [displacement,Complex.mul_im] using hy


/-- Whole strict-ray germ after mapping with the same rigid motion. -/
theorem mapped_ray_side (f : RigidMotion) (H : Plane ≃ₜ Plane)
    (hH : ∀ x, H x=f.toEquiv x)
    (P : Set Plane) (p a : Plane) (q : ℂ) (hq : ‖q‖=1)
    (reflect l : Bool)
    (ha : ∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p) =
      q*(if reflect then conj (displacement x p) else displacement x p))
    (hside : ∀ t : ℝ, 0<t → t<1 → SideAt P p a (edgePoint p a t) l) :
    ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' P) (H p) (H a) (edgePoint (H p) (H a) t) (Bool.xor l reflect) := by
  intro t ht ht1
  have hline (z : Plane) : signedLine (H p) (H a) (H z)=
      (if reflect then -1 else 1)*signedLine p a z := by
    simp only [hH]
    exact signedLine_action f p q hq reflect ha a z
  have hg := sideAt_image H P p a (edgePoint p a t) l reflect hline (hside t ht ht1)
  have he : H (edgePoint p a t)=edgePoint (H p) (H a) t := by
    simp only [hH]
    exact edgePoint_image f p a t
  rw [he] at hg
  exact hg

/-- Both actual oriented sector rays are transported together.
The only matching premise is that each mapped boundary segment has
one of the two target rays, with positive radial factor; the order
is derived from the germs and the actual rigid motion. -/
theorem congruent_sector (f : RigidMotion) (H : Plane ≃ₜ Plane)
    (hH : ∀ x, H x=f.toEquiv x)
    (P : Set Plane) (p a b u v : Plane)
    (ha : p≠a) (hb : p≠b)
    (hleft : ∀ t : ℝ, 0<t → t<1 → SideAt P p a (edgePoint p a t) true)
    (hright : ∀ t : ℝ, 0<t → t<1 → SideAt P p b (edgePoint p b t) false)
    (hu : ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' P) (H p) u (edgePoint (H p) u t) true)
    (hv : ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' P) (H p) v (edgePoint (H p) v t) false)
    (hmatch : ∀ x : Plane, (x=a ∨ x=b) →
      ∃ c : Plane, (c=u ∨ c=v) ∧ ∃ k : ℝ, 0<k ∧
        c.1-(H p).1=k*((H x).1-(H p).1) ∧
        c.2-(H p).2=k*((H x).2-(H p).2)) :
    DirectedAngle.turn (displacement u (H p)) (displacement v (H p)) =
      DirectedAngle.turn (displacement a p) (displacement b p) := by
  have hne (x : Plane) (hx : p≠x) : displacement x p≠0 := by
    intro h
    apply hx
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    apply Prod.ext
    · change x.1-p.1=0 at h1
      linarith
    · change x.2-p.2=0 at h2
      linarith
  obtain ⟨q,hq,hact⟩ := action_at f p
  have hqne : q≠0 := by intro h; rw [h,norm_zero] at hq; norm_num at hq
  apply turn_matched q _ _ _ _ hqne (hne a ha) (hne b hb)
  rcases hact with hrot|href
  · have hact' : ∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p) =
        q*(if false then conj (displacement x p) else displacement x p) := by
      simpa using hrot
    have hA := mapped_ray_side f H hH P p a q hq false true hact' hleft
    have hB := mapped_ray_side f H hH P p b q hq false false hact' hright
    obtain ⟨k,hk,hk'⟩ := match_by_side (H '' P) (H p) (H a) u v
      (fun h => ha (H.injective h)) true (by simpa using hA) hu hv
      (hmatch a (Or.inl rfl))
    obtain ⟨j,hj,hj'⟩ := match_by_side (H '' P) (H p) (H b) u v
      (fun h => hb (H.injective h)) false (by simpa using hB) hu hv
      (hmatch b (Or.inr rfl))
    left
    refine ⟨k,j,hk,hj,?_,?_⟩
    · simpa only [if_true,hH,hrot] using hk'
    · simpa only [Bool.false_eq_true,if_false,hH,hrot] using hj'
  · have hact' : ∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p) =
        q*(if true then conj (displacement x p) else displacement x p) := by
      simpa using href
    have hA := mapped_ray_side f H hH P p a q hq true true hact' hleft
    have hB := mapped_ray_side f H hH P p b q hq true false hact' hright
    obtain ⟨k,hk,hk'⟩ := match_by_side (H '' P) (H p) (H a) u v
      (fun h => ha (H.injective h)) false (by simpa using hA) hu hv
      (hmatch a (Or.inl rfl))
    obtain ⟨j,hj,hj'⟩ := match_by_side (H '' P) (H p) (H b) u v
      (fun h => hb (H.injective h)) true (by simpa using hB) hu hv
      (hmatch b (Or.inr rfl))
    right
    refine ⟨j,k,hj,hk,?_,?_⟩
    · simpa only [if_true,hH,href] using hj'
    · simpa only [Bool.false_eq_true,if_false,hH,href] using hk'

end
end PolygonDissection.RigidRayGerm
