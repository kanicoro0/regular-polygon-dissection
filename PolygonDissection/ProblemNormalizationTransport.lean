import PolygonDissection.ProblemNormalization

/-! Gnorm transport draft. No finite certificates or local geometry dependencies.
The proofs below require target build and axiom audit. -/
namespace PolygonDissection.ProblemNormalization
open ProblemStatement Set
noncomputable section

theorem mix_eq_smul (a b : Plane) (t : ℝ) :
    mix a b t = (1-t) • a + t • b := by
  rfl

theorem scaleLaw_continuous (f : Plane → Plane) (k : ℝ)
    (hf : ScaleLaw f k) : Continuous f := by
  have h : ∀ x : Plane, f x =
      mix (mix (f (0,0)) (f (0,1)) (2*x.2))
        (mix (f (0,0)) (f (1,0)) (2*x.1)) (1/2) := by
    intro x
    have hx : mix (mix (0,0) (0,1) (2*x.2))
        (mix (0,0) (1,0) (2*x.1)) (1/2) = x := by
      apply Prod.ext <;> dsimp [mix] <;> ring
    rw [← preserves_mix f k hf, ← preserves_mix f k hf,
      ← preserves_mix f k hf, hx]
  have he : f = fun x => mix (mix (f (0,0)) (f (0,1)) (2*x.2))
        (mix (f (0,0)) (f (1,0)) (2*x.1)) (1/2) := funext h
  rw [he]
  unfold mix
  fun_prop

def scaleHomeomorph (f : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hf : ScaleLaw f k) : Plane ≃ₜ Plane where
  toEquiv := f
  continuous_toFun := scaleLaw_continuous f k hf
  continuous_invFun := scaleLaw_continuous f.symm k⁻¹ (scaleLaw_symm f k hk hf)

theorem image_segment_of_scaleLaw (f : Plane → Plane) (k : ℝ)
    (hf : ScaleLaw f k) (a b : Plane) :
    f '' segment ℝ a b = segment ℝ (f a) (f b) := by
  rw [segment_eq_image, segment_eq_image, image_image]
  apply congrArg (fun g : ℝ → Plane => g '' Icc (0 : ℝ) 1)
  funext t
  simpa only [Function.comp_apply, ← mix_eq_smul] using preserves_mix f k hf a b t

theorem simplePolygon_image (f : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hf : ScaleLaw f k) {P : Set Plane} (hP : SimplePolygon P) :
    SimplePolygon (f '' P) := by
  let H := scaleHomeomorph f k hk hf
  obtain ⟨hc,hi,n,hn,v,hv,hfr,he⟩ := hP
  refine ⟨hc.image H.continuous, ?_, n, hn, f ∘ v, f.injective.comp hv, ?_, ?_⟩
  · change (interior (H '' P)).Nonempty
    rw [← H.image_interior]
    exact hi.image H
  · change frontier (H '' P) = _
    rw [← H.image_frontier, hfr, image_iUnion]
    apply congrArg (fun A : Fin n → Set Plane => ⋃ i, A i)
    funext i
    change f '' segment ℝ (v i) (v (next i)) =
      segment ℝ (f (v i)) (f (v (next i)))
    exact image_segment_of_scaleLaw f k hf _ _
  · intro i j hij x hx
    obtain ⟨y,rfl⟩ := f.surjective x
    have hmem : y ∈ edge v i ∩ edge v j := by
      have h₁ := image_segment_of_scaleLaw f k hf (v i) (v (next i))
      have h₂ := image_segment_of_scaleLaw f k hf (v j) (v (next j))
      change f y ∈ segment ℝ (f (v i)) (f (v (next i))) ∩
        segment ℝ (f (v j)) (f (v (next j))) at hx
      rw [← h₁, ← h₂] at hx
      exact ⟨f.injective.mem_set_image.mp hx.1, f.injective.mem_set_image.mp hx.2⟩
    obtain ⟨h₁,h₂⟩ := he i j hij y hmem
    exact ⟨h₁.imp (congrArg f) (congrArg f), h₂.imp (congrArg f) (congrArg f)⟩

theorem dissection_transport (L R : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hL : ScaleLaw L k) (hR : ScaleLaw R k) {P Q : Set Plane} {n : ℕ}
    (h : CommonDissection SimplePolygon P Q n) :
    CommonDissection SimplePolygon (L '' P) (R '' Q) n := by
  obtain ⟨pieces,g,hkind,hP,hQ,hdisP,hdisQ⟩ := h
  let LH := scaleHomeomorph L k hk hL
  let RH := scaleHomeomorph R k hk hR
  have hpiece : ∀ i, (transportMotion L R k hk hL hR (g i)).toEquiv ''
      (L '' pieces i) = R '' ((g i).toEquiv '' pieces i) := by
    intro i
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨(g i).toEquiv x, ⟨x,hx,rfl⟩, by simp [transportMotion]⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨L x,⟨x,hx,rfl⟩,by simp [transportMotion]⟩
  refine ⟨fun i => L '' pieces i, fun i => transportMotion L R k hk hL hR (g i),
    fun i => simplePolygon_image L k hk hL (hkind i), ?_, ?_, ?_, ?_⟩
  · rw [← hP, image_iUnion]
  · simp_rw [hpiece]
    rw [← hQ, image_iUnion]
  · intro i j hij
    change Disjoint (interior (LH '' pieces i)) (interior (LH '' pieces j))
    rw [← LH.image_interior, ← LH.image_interior]
    exact Set.disjoint_left.mpr (fun z hz hz' => by
      obtain ⟨x,hx,rfl⟩ := hz
      exact Set.disjoint_left.mp (hdisP hij) hx (LH.injective.mem_set_image.mp hz'))
  · intro i j hij
    rw [hpiece, hpiece]
    change Disjoint (interior (RH '' ((g i).toEquiv '' pieces i)))
      (interior (RH '' ((g j).toEquiv '' pieces j)))
    rw [← RH.image_interior, ← RH.image_interior]
    exact Set.disjoint_left.mpr (fun z hz hz' => by
      obtain ⟨x,hx,rfl⟩ := hz
      exact Set.disjoint_left.mp (hdisQ hij) hx (RH.injective.mem_set_image.mp hz'))

end
end PolygonDissection.ProblemNormalization
