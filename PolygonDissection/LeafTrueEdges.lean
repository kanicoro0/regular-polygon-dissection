import PolygonDissection.LeafRigidCorners
import PolygonDissection.LeafComponentCount

/-! True-edge transport and complete-overlap involution.
The occurrence type is supplied by the common raw witness; no numbering
or new finite semantics is introduced. Unbuilt draft. -/
namespace PolygonDissection.LeafTrueEdges
open ProblemStatement ProblemNormalization LeafRigidCorners Set
noncomputable section

/-- Intrinsic unordered true-edge criterion. The equivalence with consecutive
true corners of the existing raw face remains a geometric obligation. -/
def trueEdge (P : Set Plane) (a b : Plane) : Prop :=
  a ≠ b ∧ trueCorner P a ∧ trueCorner P b ∧
    segment ℝ a b ⊆ frontier P ∧
    ∀ x ∈ segment ℝ a b, trueCorner P x → x = a ∨ x = b

theorem trueEdge_image_iff (f : RigidMotion) (P : Set Plane) (a b : Plane) :
    trueEdge (f.toEquiv '' P) (f.toEquiv a) (f.toEquiv b) ↔ trueEdge P a b := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  have hs := image_segment_of_scaleLaw f.toEquiv 1 (rigid_scale f) a b
  have hf : f.toEquiv '' frontier P = frontier (f.toEquiv '' P) :=
    H.image_frontier P
  constructor
  · rintro ⟨hn,ha,hb,hsub,hend⟩
    refine ⟨fun h => hn (congrArg f.toEquiv h),
      (trueCorner_image_iff f P a).mp ha,
      (trueCorner_image_iff f P b).mp hb, ?_, ?_⟩
    · intro x hx
      have hx' : f.toEquiv x ∈ segment ℝ (f.toEquiv a) (f.toEquiv b) :=
        hs ▸ (show f.toEquiv x ∈ f.toEquiv '' segment ℝ a b from ⟨x,hx,rfl⟩)
      have h := hsub hx'
      rw [← hf] at h
      exact f.toEquiv.injective.mem_set_image.mp h
    · intro x hx hc
      have hx' : f.toEquiv x ∈ segment ℝ (f.toEquiv a) (f.toEquiv b) :=
        hs ▸ (show f.toEquiv x ∈ f.toEquiv '' segment ℝ a b from ⟨x,hx,rfl⟩)
      rcases hend _ hx' ((trueCorner_image_iff f P x).mpr hc) with h | h
      · exact Or.inl (f.toEquiv.injective h)
      · exact Or.inr (f.toEquiv.injective h)
  · rintro ⟨hn,ha,hb,hsub,hend⟩
    refine ⟨fun h => hn (f.toEquiv.injective h),
      (trueCorner_image_iff f P a).mpr ha,
      (trueCorner_image_iff f P b).mpr hb, ?_, ?_⟩
    · intro y hy
      rw [← hs] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      rw [← hf]
      exact ⟨x,hsub hx,rfl⟩
    · intro y hy hc
      rw [← hs] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      rcases hend x hx ((trueCorner_image_iff f P x).mp hc) with h | h
      · exact Or.inl (congrArg f.toEquiv h)
      · exact Or.inr (congrArg f.toEquiv h)

section Overlap
variable {E X L : Type*}
variable (p q : E → X) (placement : E → L)

/-- Oriented true edges with opposite endpoints in the same placement.
The local two-side law must prove uniqueness of such an occurrence. -/
def opposite (a b : E) : Prop :=
  placement a = placement b ∧ p a = q b ∧ q a = p b

theorem opposite_symm {a b : E} (h : opposite p q placement a b) :
    opposite p q placement b a :=
  ⟨h.1.symm,h.2.2.symm,h.2.1.symm⟩

theorem opposite_ne (hne : ∀ a, p a ≠ q a) {a b : E}
    (h : opposite p q placement a b) : a ≠ b := by
  intro he
  subst b
  exact hne a h.2.1

/-- Partial matching from actual endpoint equality. Unmatched edges are
fixed. The only uniqueness obligation is local, not a graph condition. -/
def overlap (a : E) : E := by
  classical
  exact if h : ∃ b, opposite p q placement a b then Classical.choose h else a

theorem overlap_of_opposite
    (hu : ∀ a b c, opposite p q placement a b →
      opposite p q placement a c → b = c)
    {a b : E} (h : opposite p q placement a b) :
    overlap p q placement a = b := by
  classical
  unfold overlap
  rw [dif_pos (show ∃ c, opposite p q placement a c from ⟨b,h⟩)]
  exact hu a _ b (Classical.choose_spec _) h

theorem overlap_involutive
    (hu : ∀ a b c, opposite p q placement a b →
      opposite p q placement a c → b = c) :
    Function.Involutive (overlap p q placement) := by
  intro a
  classical
  by_cases h : ∃ b, opposite p q placement a b
  · obtain ⟨b,hb⟩ := h
    rw [overlap_of_opposite p q placement hu hb,
      overlap_of_opposite p q placement hu (opposite_symm p q placement hb)]
  · have he : overlap p q placement a = a := by
      unfold overlap
      rw [dif_neg h]
    rw [he,he]

theorem overlap_fixed_iff (hne : ∀ a, p a ≠ q a)
    (hu : ∀ a b c, opposite p q placement a b →
      opposite p q placement a c → b = c) (a : E) :
    overlap p q placement a = a ↔ ¬ ∃ b, opposite p q placement a b := by
  classical
  constructor
  · intro he h
    obtain ⟨b,hb⟩ := h
    exact opposite_ne p q placement hne hb
      (he.symm.trans (overlap_of_opposite p q placement hu hb))
  · intro h
    unfold overlap
    rw [dif_neg h]

end Overlap
end
end PolygonDissection.LeafTrueEdges
