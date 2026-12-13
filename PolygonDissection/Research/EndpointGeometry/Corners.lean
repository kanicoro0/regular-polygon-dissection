import PolygonDissection.Research.EndpointGeometry.Join
import PolygonDissection.LeafProjectedTargetStops

/-! # Fixed flags over the corners of the host -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafCornerOccurrences CellOwnerWitness
open LeafPairTransport LeafRawTargetProfile LeafProjectedArea CellKernelCount
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

structure CornerProfile (C : Finset Plane) : Prop where
  stop : ∀ d, d.1 = none → (IsCorner w d ↔ w.data.start d ∈ C)
  cover : ∀ p ∈ C, ∃ d, w.data.start d = p ∧ d.1 = none

def outsideLabel {C : Finset Plane} (c : CornerProfile w C) (e : Outside w) : ↥C × Bool :=
  let a := (atCorner w e.val).1
  (⟨foot w e.val, corner_foot w e.val ▸ (c.stop a.val ((corner_owner w e.val).trans e.property)).mp a.property⟩,
    (atCorner w e.val).2)

theorem outsideLabel_bijective {C : Finset Plane} (c : CornerProfile w C) :
    Function.Bijective (outsideLabel w c) := by
  constructor
  · intro e f eq
    apply Subtype.ext
    apply (atCorner w).injective
    have bits := congrArg (fun z : ↥C × Bool => z.2) eq
    refine Prod.ext ?_ bits
    apply Subtype.ext
    apply LeafRawBridge.raw_owner_start_injective
    · exact ((corner_owner w e.val).trans e.property).trans ((corner_owner w f.val).trans f.property).symm
    · exact (corner_foot w e.val).trans
        ((congrArg (fun z : ↥C × Bool => z.1.val) eq).trans (corner_foot w f.val).symm)
  · rintro ⟨⟨p,hp⟩,b⟩
    obtain ⟨d,hs,he⟩ := c.cover p hp
    let a : Corner w.data := ⟨d,(c.stop d he).mpr (hs ▸ hp)⟩
    let f := (atCorner w).symm (a,b)
    have hf : atCorner w f = (a,b) := (atCorner w).apply_symm_apply _
    have ext : Exterior w f := by rw [Exterior,← corner_owner,hf]; exact he
    have bits := congrArg (fun z : Corner w.data × Bool => z.2) hf
    refine ⟨⟨f,ext⟩,Prod.ext (Subtype.ext ?_) bits⟩
    change foot w f = p
    rw [← corner_foot,hf]; exact hs

/-- The two labels are the incoming and outgoing exterior incidences. Their
real partners may belong to different pieces at the same physical corner. -/
def fixedLabels (h : RayUnique w) {C : Finset Plane} (c : CornerProfile w C) :
    Leaf (localJoin w h) ≃ ↥C × Bool :=
  (fixedEquivExterior w h).trans (Equiv.ofBijective _ (outsideLabel_bijective w c))

theorem fixedLabels_point (h : RayUnique w) {C : Finset Plane} (c : CornerProfile w C)
    (d : Leaf (localJoin w h)) : ((fixedLabels w h c d).1 : Plane) = foot w d.val.val :=
  fixedEquiv_foot w h d

/-- The actual fibre over one specified physical corner has two elements. -/
def fixedAtEquiv (h : RayUnique w) {C : Finset Plane} (c : CornerProfile w C) (p : ↥C) :
    {x : Leaf (localJoin w h) // foot w x.val.val = p.val} ≃ Bool := by
  let L := fixedLabels w h c
  refine { toFun := fun d => (L d.val).2
           invFun := fun b => ⟨L.symm (p,b),?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · exact (fixedLabels_point w h c _).symm.trans
      (congrArg (fun z : ↥C × Bool => z.1.val) (L.apply_symm_apply (p,b)))
  · intro d
    apply Subtype.ext
    apply L.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (Subtype.ext (d.property.symm.trans (fixedLabels_point w h c d.val).symm)) rfl
  · intro b
    exact congrArg (fun z : ↥C × Bool => z.2) (L.apply_symm_apply (p,b))

variable {P : A → Set Plane}
theorem triangle_profile (t : Raw (withExterior (triangle unitAreaSide) P)) :
    CornerProfile t triangleCorners :=
  ⟨triangle_stop_iff t, fun p hp => (triangle_corner_raw t p hp).2⟩

theorem square_profile (s : Raw (withExterior (square 1) P)) :
    CornerProfile s squareCorners :=
  ⟨square_stop_iff s, fun p hp => (square_corner_raw s p hp).2⟩

end
end PolygonDissection.Research.EndpointGeometry
