import PolygonDissection.InteriorScope

namespace PolygonDissection.InteriorScope
open Set ProblemStatement ProblemNormalization
noncomputable section

theorem image_interiorConnectedPolygon {P : Set Plane} (h : InteriorConnectedPolygon P)
    (f : Plane ≃ Plane) {k : ℝ} (nz : k ≠ 0) (law : ScaleLaw f k) :
    InteriorConnectedPolygon (f '' P) := by
  let H := scaleHomeomorph f k nz law
  obtain ⟨⟨compact,conn,_,n,a,b,bd⟩,ins⟩ := h
  have inside : IsConnected (interior (H '' P)) := H.image_interior P ▸ ins.image H H.continuous.continuousOn
  refine ⟨⟨compact.image H.continuous,conn.image H H.continuous.continuousOn,
    inside.nonempty,n,f ∘ a,f ∘ b,?_⟩,inside⟩
  change frontier (H '' P) = _
  rw [← H.image_frontier,bd,image_iUnion]
  exact congrArg (fun K : Fin n → Set Plane => ⋃ i, K i)
    (funext fun i => image_segment_of_scaleLaw f k law (a i) (b i))

private theorem disjoint_image {P Q : Set Plane} (H : Plane ≃ₜ Plane)
    (d : Disjoint (interior P) (interior Q)) :
    Disjoint (interior (H '' P)) (interior (H '' Q)) := by
  rw [← H.image_interior,← H.image_interior, Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ hy
  exact Set.disjoint_left.mp d hx (H.injective.mem_set_image.mp hy)

private theorem transport {n : ℕ} {T S : Set Plane}
    (h : CommonDissection InteriorConnectedPolygon T S n)
    (L R : Plane ≃ Plane) {k : ℝ} (nz : k ≠ 0) (hl : ScaleLaw L k) (hr : ScaleLaw R k) :
    CommonDissection InteriorConnectedPolygon (L '' T) (R '' S) n := by
  obtain ⟨P,g,hkind,ht,hs,dt,ds⟩ := h
  let motion i := transportMotion L R k nz hl hr (g i)
  have im (i) : (motion i).toEquiv '' (L '' P i) = R '' ((g i).toEquiv '' P i) := by
    rw [image_image,image_image]
    apply congrArg (fun f : Plane → Plane => f '' P i)
    funext x; simp [motion,transportMotion]
  refine ⟨fun i => L '' P i,motion,fun i => image_interiorConnectedPolygon (hkind i) L nz hl,
    by rw [← ht,image_iUnion],?_,fun _ _ hij => disjoint_image (scaleHomeomorph L k nz hl) (dt hij),?_⟩
  · simp_rw [im]; rw [← hs,image_iUnion]
  · intro i j hij
    rw [im,im]; exact disjoint_image (scaleHomeomorph R k nz hr) (ds hij)

theorem general_of_normalized (normalized : NormalizedGoal InteriorConnectedPolygon) :
    interiorConnectedGoal := by
  rintro a s ha hs area T S ⟨f,rfl⟩ ⟨g,rfl⟩ ⟨n,hn,hd⟩
  have hc := inv_pos.mpr hs
  let D := dilation s⁻¹ hc.ne'
  let frame (u : RigidMotion) := u.toEquiv.symm.trans D
  have law (u : RigidMotion) : ScaleLaw (frame u) ((s⁻¹)^2) := by
    have hu : ScaleLaw u.toEquiv 1 := fun x y => by simpa using u.preserves x y
    change ScaleLaw (D ∘ u.toEquiv.symm) _
    simpa only [mul_one] using scaleLaw_comp u.toEquiv.symm D 1 ((s⁻¹)^2)
      (by simpa using scaleLaw_symm _ 1 one_ne_zero hu) (dilation_scale _ _)
  have image (u : RigidMotion) (P : Set Plane) : frame u '' (u.toEquiv '' P) = D '' P := by
    rw [image_image]; apply congrArg (fun k : Plane → Plane => k '' P); funext x; simp [frame]
  have h := transport hd (frame f) (frame g) (pow_ne_zero 2 hc.ne') (law f) (law g)
  rw [image,image] at h
  dsimp only [D] at h
  rw [dilation_triangle,normalized_side a s ha hs area,dilation_square s _ hs hc,inv_mul_cancel₀ hs.ne'] at h
  exact normalized ⟨n,hn,h⟩

end
end PolygonDissection.InteriorScope
#print axioms PolygonDissection.InteriorScope.general_of_normalized
