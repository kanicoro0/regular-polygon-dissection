import PolygonDissection.LeafRawBridge
import PolygonDissection.CellOrientation

/-! Derive the orientation of the actual RigidMotion from its existing
distance axiom and the verified interpolation law. No new orientation
assumption on a dissection; no complex angle API needed here. -/
namespace PolygonDissection.LeafRigidOrientation
open Set ProblemStatement ProblemNormalization LeafRigidCorners LeafRawBridge
open AffineSectorTransport hiding Plane
open CellOrientation GeometricSubdivision
noncomputable section

def colX (f : RigidMotion) : Plane := f.toEquiv (1,0) - f.toEquiv (0,0)
def colY (f : RigidMotion) : Plane := f.toEquiv (0,1) - f.toEquiv (0,0)
def orientation (f : RigidMotion) : ℝ := det (colX f) (colY f)

theorem coordinate_affine (f : RigidMotion) (p : Plane) :
    f.toEquiv p = affine (f.toEquiv (0,0)) (colX f) (colY f) p := by
  have hx : (2*p.1,0) = mix (0,0) (1,0) (2*p.1) := by
    apply Prod.ext <;> simp [mix]
  have hy : (0,2*p.2) = mix (0,0) (0,1) (2*p.2) := by
    apply Prod.ext <;> simp [mix]
  have hp : p = mix (2*p.1,0) (0,2*p.2) (1/2) := by
    apply Prod.ext <;> dsimp [mix] <;> ring
  have h := rigid_preserves_mix f (2*p.1,0) (0,2*p.2) (1/2)
  rw [← hp] at h
  have hx' := rigid_preserves_mix f (0,0) (1,0) (2*p.1)
  have hy' := rigid_preserves_mix f (0,0) (0,1) (2*p.2)
  rw [← hx] at hx'
  rw [← hy] at hy'
  rw [hx',hy'] at h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    dsimp [mix,affine,colX,colY] at he ⊢
    linarith only [he]
  · have he := congrArg Prod.snd h
    dsimp [mix,affine,colX,colY] at he ⊢
    linarith only [he]

theorem orthonormal (f : RigidMotion) :
    (colX f).1^2 + (colX f).2^2 = 1 ∧
    (colY f).1^2 + (colY f).2^2 = 1 ∧
    (colX f).1*(colY f).1 + (colX f).2*(colY f).2 = 0 := by
  have hx := f.preserves (1,0) (0,0)
  have hy := f.preserves (0,1) (0,0)
  have hd := f.preserves (1,0) (0,1)
  norm_num [sqDist] at hx hy hd
  dsimp [colX,colY]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hx]
  · nlinarith only [hy]
  · nlinarith only [hx,hy,hd]

theorem orientation_sq (f : RigidMotion) : orientation f ^ 2 = 1 := by
  obtain ⟨hx,hy,hxy⟩ := orthonormal f
  unfold orientation det
  calc
    _ = ((colX f).1^2+(colX f).2^2)*((colY f).1^2+(colY f).2^2) -
        ((colX f).1*(colY f).1+(colX f).2*(colY f).2)^2 := by ring
    _ = 1 := by rw [hx,hy,hxy]; norm_num

theorem orientation_cases (f : RigidMotion) :
    orientation f = 1 ∨ orientation f = -1 := by
  have h := orientation_sq f
  have he : (orientation f-1)*(orientation f+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with h | h
  · left; linarith
  · right; linarith

theorem signedLine_image (f : RigidMotion) (a b z : Plane) :
    signedLine (f.toEquiv a) (f.toEquiv b) (f.toEquiv z) =
      orientation f * signedLine a b z := by
  rw [coordinate_affine f a,coordinate_affine f b,coordinate_affine f z]
  unfold signedLine orientation det affine
  ring

theorem sideAt_image (f : RigidMotion) (P : Set Plane)
    (a b p : Plane) (h : SideAt P a b p true) :
    SideAt (f.toEquiv '' P) (f.toEquiv a) (f.toEquiv b) (f.toEquiv p)
      (decide (orientation f = 1)) := by
  classical
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  obtain ⟨U,hU,hp,hside⟩ := h
  refine ⟨H '' U,H.isOpenMap U hU,⟨p,hp,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change H z ∈ interior (H '' P) ↔ _
  rw [← H.image_interior,H.injective.mem_set_image]
  change z ∈ interior P ↔
    (if decide (orientation f = 1) then
      0 < signedLine (f.toEquiv a) (f.toEquiv b) (f.toEquiv z)
      else signedLine (f.toEquiv a) (f.toEquiv b) (f.toEquiv z) < 0)
  rw [signedLine_image]
  rcases orientation_cases f with he | he
  · simpa [he,show (-1 : ℝ) ≠ 1 by norm_num] using hside z hz
  · simpa [he,show (-1 : ℝ) ≠ 1 by norm_num] using hside z hz

/-- At a common strict sample, an interior-left oriented segment
cannot have an orientation inconsistent with the determinant.
This consumes the old SideAt predicate, not a new orientation witness. -/
theorem matching_orientation (f : RigidMotion) (P : Set Plane)
    (a b : Plane) (t : ℝ) (hne : a ≠ b)
    (hP : SideAt P a b (edgePoint a b t) true)
    (hQ : SideAt (f.toEquiv '' P) (f.toEquiv a) (f.toEquiv b)
      (f.toEquiv (edgePoint a b t)) true) :
    orientation f = 1 := by
  have h := sideAt_image f P a b (edgePoint a b t) hP
  have hp : f.toEquiv (edgePoint a b t) =
      edgePoint (f.toEquiv a) (f.toEquiv b) t := by
    simp only [← LeafRawBridge.mix_eq_edgePoint,rigid_preserves_mix]
  rw [hp] at h hQ
  have hh := sideAt_unique _ _ _ t
    (fun he => hne (f.toEquiv.injective he)) _ _ h hQ
  exact of_decide_eq_true hh

/-- Positive rescaling of a ray preserves the exact local side
predicate at any common sample point. -/
theorem sideAt_scale (P : Set Plane) (a b c z : Plane)
    (k : ℝ) (hk : 0 < k)
    (hx : c.1-a.1 = k*(b.1-a.1))
    (hy : c.2-a.2 = k*(b.2-a.2))
    (l : Bool) (h : SideAt P a b z l) : SideAt P a c z l := by
  obtain ⟨U,hU,hz,hs⟩ := h
  refine ⟨U,hU,hz,?_⟩
  intro w hw
  have he : signedLine a c w = k*signedLine a b w := by
    unfold signedLine det
    dsimp only
    rw [hx,hy]
    ring
  rw [he]
  cases l
  · exact (hs w hw).trans (mul_neg_iff_pos_left hk).symm
  · exact (hs w hw).trans (mul_pos_iff_of_pos_left hk).symm

/-- Compare an actual source outgoing segment with either target ray.
The target ray can have a different length and subdivision. Its
outward side bit is true for outgoing and false for reversed incoming. -/
theorem matched_ray_orientation (f : RigidMotion) (P Q : Set Plane)
    (hPQ : f.toEquiv '' P = Q) (a b c : Plane)
    (hne : a ≠ b) (k : ℝ) (hk : 0 < k)
    (hx : c.1-(f.toEquiv a).1 = k*((f.toEquiv b).1-(f.toEquiv a).1))
    (hy : c.2-(f.toEquiv a).2 = k*((f.toEquiv b).2-(f.toEquiv a).2))
    (hP : ∀ t : ℝ, 0 < t → t < 1 →
      SideAt P a b (edgePoint a b t) true)
    (l : Bool)
    (hQ : ∀ t : ℝ, 0 < t → t < 1 →
      SideAt Q (f.toEquiv a) c (edgePoint (f.toEquiv a) c t) l) :
    decide (orientation f = 1) = l := by
  classical
  let t := min 1 k / 2
  have ht : 0 < t := half_pos (lt_min zero_lt_one hk)
  have ht1 : t < 1 := by
    have hh := min_le_left (1:ℝ) k
    dsimp [t]
    linarith
  have htk : t < k := by
    have hh := min_le_right (1:ℝ) k
    dsimp [t]
    linarith
  have hu : 0 < t/k := div_pos ht hk
  have hu1 : t/k < 1 := (div_lt_one hk).mpr htk
  have hpoint : f.toEquiv (edgePoint a b t) =
      edgePoint (f.toEquiv a) c (t/k) := by
    rw [← mix_eq_edgePoint,rigid_preserves_mix,mix_eq_edgePoint]
    apply Prod.ext
    · dsimp [edgePoint]
      rw [hx]
      field_simp [hk.ne'] <;> ring
    · dsimp [edgePoint]
      rw [hy]
      field_simp [hk.ne'] <;> ring
  have hs := sideAt_image f P a b (edgePoint a b t) (hP t ht ht1)
  rw [hPQ,hpoint] at hs
  have hs' := sideAt_scale Q (f.toEquiv a) (f.toEquiv b) c _
    k hk hx hy _ hs
  have hc : f.toEquiv a ≠ c := by
    intro h
    have h0 : f.toEquiv a = f.toEquiv b := by
      apply Prod.ext
      · rw [← h] at hx
        have hh : k*((f.toEquiv b).1-(f.toEquiv a).1)=0 := by linarith only [hx]
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hk.ne')).symm
      · rw [← h] at hy
        have hh : k*((f.toEquiv b).2-(f.toEquiv a).2)=0 := by linarith only [hy]
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hk.ne')).symm
    exact hne (f.toEquiv.injective h0)
  exact sideAt_unique Q _ _ (t/k) hc _ _ hs' (hQ _ hu hu1)

end
end PolygonDissection.LeafRigidOrientation
