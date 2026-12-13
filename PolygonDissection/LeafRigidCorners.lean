import PolygonDissection.ProblemNormalizationTransport
import PolygonDissection.CornerSlots

/-! Rigid transport of the intrinsic true-corner predicate.
No chosen polygon vertex list or kernel numbering is used.
The local straightness predicate is defined on the actual frontier.
The equivalence with retained raw corners is a separate geometric obligation.
Unverified draft. -/
namespace PolygonDissection.LeafRigidCorners
open ProblemStatement ProblemNormalization Set
noncomputable section

/-- A boundary point lies strictly inside a locally straight boundary segment. -/
def locallyStraight (P : Set Plane) (p : Plane) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
    ∃ a b : Plane, a ≠ b ∧
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = mix a b t) ∧
      frontier P ∩ U = segment ℝ a b ∩ U

def trueCorner (P : Set Plane) (p : Plane) : Prop :=
  p ∈ frontier P ∧ ¬ locallyStraight P p

theorem rigid_scale (f : RigidMotion) : ScaleLaw f.toEquiv 1 := by
  intro x y
  simpa only [one_mul] using f.preserves x y

theorem image_inter_equiv (f : Plane ≃ Plane) (A B : Set Plane) :
    f '' (A ∩ B) = f '' A ∩ f '' B := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
  · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,h⟩⟩
    exact ⟨x,⟨hx, (f.injective h).symm ▸ hy⟩,rfl⟩

theorem straight_image (f : RigidMotion) {P : Set Plane} {p : Plane}
    (h : locallyStraight P p) :
    locallyStraight (f.toEquiv '' P) (f.toEquiv p) := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  obtain ⟨U,hU,hp,a,b,hab,⟨t,ht,ht',he⟩,hseg⟩ := h
  refine ⟨H '' U,H.isOpenMap U hU,⟨p,hp,rfl⟩,
    f.toEquiv a,f.toEquiv b,fun h => hab (f.toEquiv.injective h),
    ⟨t,ht,ht',?_⟩,?_⟩
  · rw [he, rigid_preserves_mix]
  · change frontier (H '' P) ∩ H '' U =
      segment ℝ (f.toEquiv a) (f.toEquiv b) ∩ H '' U
    rw [← H.image_frontier]
    change f.toEquiv '' frontier P ∩ f.toEquiv '' U = _
    rw [← image_inter_equiv, hseg, image_inter_equiv,
      image_segment_of_scaleLaw _ 1 (rigid_scale f)]
    rfl

def inverseMotion (f : RigidMotion) : RigidMotion where
  toEquiv := f.toEquiv.symm
  preserves := by
    intro x y
    have h := f.preserves (f.toEquiv.symm x) (f.toEquiv.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm

theorem straight_image_iff (f : RigidMotion) (P : Set Plane) (p : Plane) :
    locallyStraight (f.toEquiv '' P) (f.toEquiv p) ↔ locallyStraight P p := by
  constructor
  · intro h
    have hh := straight_image (inverseMotion f) h
    change locallyStraight (f.toEquiv.symm '' (f.toEquiv '' P))
      (f.toEquiv.symm (f.toEquiv p)) at hh
    rw [Set.image_image] at hh
    have he : (fun x : Plane => f.toEquiv.symm (f.toEquiv x)) = id := by
      funext x
      exact f.toEquiv.symm_apply_apply x
    rw [he, Set.image_id] at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · exact straight_image f

theorem trueCorner_image_iff (f : RigidMotion) (P : Set Plane) (p : Plane) :
    trueCorner (f.toEquiv '' P) (f.toEquiv p) ↔ trueCorner P p := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  unfold trueCorner
  rw [straight_image_iff]
  change H p ∈ frontier (H '' P) ∧ _ ↔ _
  rw [← H.image_frontier, H.injective.mem_set_image]

end
end PolygonDissection.LeafRigidCorners
