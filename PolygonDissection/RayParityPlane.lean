import PolygonDissection.RayParityGeometry

open Set
namespace PolygonDissection.RayParityPlane
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry RayParityGeometry

def shearX (c : ℝ) (p : Plane) : ℝ := p.1 + c*p.2

theorem continuous_shearX (c : ℝ) : Continuous (shearX c) := by
  unfold shearX
  fun_prop

/-- Avoid only the finitely many forbidden slopes of actual edges,
not the horizontal coincidences of every pair of vertices. -/
theorem exists_nonvertical {E : Type*} [Fintype E]
    (a b : E → Plane) (hne : ∀ e, a e ≠ b e) :
    ∃ c : ℝ, ∀ e, shearX c (a e) ≠ shearX c (b e) := by
  classical
  let forbidden := (Finset.univ : Finset E).image
    (fun e => ((a e).1-(b e).1)/((b e).2-(a e).2))
  obtain ⟨c,hc⟩ := forbidden.exists_not_mem
  refine ⟨c,?_⟩
  intro e he
  by_cases h : (b e).2 = (a e).2
  · apply hne e
    apply Prod.ext
    · unfold shearX at he
      rw [h] at he
      linarith
    · exact h.symm
  · apply hc
    apply Finset.mem_image.mpr
    refine ⟨e,Finset.mem_univ _,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    unfold shearX at he
    linarith

theorem shear_edgePoint (c : ℝ) (a b : Plane) (t : ℝ) :
    shearX c (edgePoint a b t) =
      shearX c a + t*(shearX c b-shearX c a) := by
  unfold shearX edgePoint
  dsimp
  ring

/-- Interpolation in sheared coordinates is exactly membership in the
original closed straight cell. This does not move the actual polygon. -/
theorem mem_edge_iff (c : ℝ) (a b p : Plane)
    (hab : shearX c a < shearX c b) :
    p ∈ edgeSet a b ↔
      shearX c a ≤ shearX c p ∧ shearX c p ≤ shearX c b ∧
      p.2 = height (shearX c a) (shearX c b) a.2 b.2 (shearX c p) := by
  have hd : 0 < shearX c b-shearX c a := sub_pos.mpr hab
  have hn := ne_of_gt hd
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [shear_edgePoint]
    refine ⟨?_,?_,?_⟩
    · nlinarith [mul_nonneg ht.1 (le_of_lt hd)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (le_of_lt hd)]
    · change a.2+t*(b.2-a.2) =
        height (shearX c a) (shearX c b) a.2 b.2
          (shearX c a + t*(shearX c b-shearX c a))
      unfold height
      field_simp [hn] <;> ring
  · rintro ⟨ha,hb,hy⟩
    let t := (shearX c p-shearX c a)/(shearX c b-shearX c a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (le_of_lt hd)
    have ht1 : t ≤ 1 := by
      dsimp [t]
      apply (div_le_iff₀ hd).mpr
      linarith
    refine ⟨t,⟨ht0,ht1⟩,?_⟩
    have hX : shearX c (edgePoint a b t) = shearX c p := by
      rw [shear_edgePoint]
      dsimp [t]
      field_simp [hn] <;> ring
    have hY : (edgePoint a b t).2 = p.2 := by
      change a.2+t*(b.2-a.2) = p.2
      rw [hy]
      unfold height t
      ring
    apply Prod.ext
    · unfold shearX at hX
      rw [hY] at hX
      linarith
    · exact hY

/-- The geometric off-edge premise is now just nonmembership in the
original closed cell. -/
theorem off_edge (c : ℝ) (a b p : Plane)
    (hab : shearX c a < shearX c b) (hp : p ∉ edgeSet a b)
    (ha : shearX c a ≤ shearX c p) (hb : shearX c p ≤ shearX c b) :
    p.2 ≠ height (shearX c a) (shearX c b) a.2 b.2 (shearX c p) :=
  fun hy => hp ((mem_edge_iff c a b p hab).mpr ⟨ha,hb,hy⟩)

/-- A vertical displacement in the chosen horizontal coordinate is an
ordinary continuous straight path in the original plane. -/
def transverse (c : ℝ) (p : Plane) (t : ℝ) : Plane :=
  (p.1-c*t,p.2+t)

theorem transverse_zero (c : ℝ) (p : Plane) : transverse c p 0 = p := by
  simp [transverse]

theorem continuous_transverse (c : ℝ) (p : Plane) :
    Continuous (transverse c p) := by
  unfold transverse
  fun_prop

theorem transverse_shearX (c : ℝ) (p : Plane) (t : ℝ) :
    shearX c (transverse c p t) = shearX c p := by
  unfold shearX transverse
  dsimp
  ring

section FiniteCells
open RayParityAlgebra
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

noncomputable def planeValue (c : ℝ) (P : V → Plane)
    (u v : E → V) (w : E → ZMod 2) : Plane → ZMod 2 :=
  value (shearX c) Prod.snd (fun a => shearX c (P a)) (fun a => (P a).2) u v w

/-- The local-constancy premise now uses the original closed cells only. -/
theorem plane_value_locally_constant (c : ℝ) (P : V → Plane)
    (u v : E → V) (w : E → ZMod 2)
    (horder : ∀ e, shearX c (P (u e)) < shearX c (P (v e)))
    (heven : ∀ a, incidence u v w a = 0) (p : Plane)
    (hoff : ∀ e, p ∉ edgeSet (P (u e)) (P (v e))) :
    ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, planeValue c P u v w z = planeValue c P u v w p :=
  value_locally_constant (shearX c) Prod.snd (continuous_shearX c) continuous_snd
    (fun a => shearX c (P a)) (fun a => (P a).2) u v w horder heven p
    (fun e => off_edge c (P (u e)) (P (v e)) p (horder e) (hoff e))

/-- At the actual cell midpoint, arbitrarily small transverse samples
have the required parity difference. The caller's neighborhood can
include both owners' interior germs and their boundary trace values. -/
theorem midpoint_cross (c : ℝ) (P : V → Plane)
    (u v : E → V) (w : E → ZMod 2)
    (horder : ∀ e, shearX c (P (u e)) < shearX c (P (v e))) (e : E)
    (p : Plane) (hp : p = edgePoint (P (u e)) (P (v e)) (1/2))
    (hoff : ∀ f, f ≠ e → p ∉ edgeSet (P (u f)) (P (v f)))
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ t : ℝ, 0 < t ∧ transverse c p (-t) ∈ N ∧ transverse c p t ∈ N ∧
      planeValue c P u v w (transverse c p (-t)) -
        planeValue c P u v w (transverse c p t) = w e := by
  have ha : shearX c (P (u e)) < shearX c p := by
    rw [hp,shear_edgePoint]
    linarith [horder e]
  have hb : shearX c p < shearX c (P (v e)) := by
    rw [hp,shear_edgePoint]
    linarith [horder e]
  have hmem : p ∈ edgeSet (P (u e)) (P (v e)) := by
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,hp.symm⟩
  have hheight := ((mem_edge_iff c (P (u e)) (P (v e)) p (horder e)).mp hmem).2.2
  obtain ⟨U,hU,hpU,hcross⟩ := value_cross (shearX c) Prod.snd
    (continuous_shearX c) continuous_snd
    (fun a => shearX c (P a)) (fun a => (P a).2) u v w horder p e ha hb hheight
    (fun f hf => off_edge c (P (u f)) (P (v f)) p (horder f) (hoff f hf))
  let W := transverse c p ⁻¹' (N ∩ U)
  have hW : IsOpen W := (hN.inter hU).preimage (continuous_transverse c p)
  have h0 : (0 : ℝ) ∈ W := by
    change transverse c p 0 ∈ N ∩ U
    rw [transverse_zero]
    exact ⟨hpN,hpU⟩
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW 0 h0
  let t := r/2
  have ht : 0 < t := by dsimp [t]; linarith
  have hplus : t ∈ W := hrW (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    dsimp [t]
    linarith)
  have hminus : -t ∈ W := hrW (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg (neg_neg_of_pos ht),neg_neg]
    dsimp [t]
    linarith)
  change transverse c p t ∈ N ∩ U at hplus
  change transverse c p (-t) ∈ N ∩ U at hminus
  refine ⟨t,ht,hminus.1,hplus.1,?_⟩
  exact hcross _ hminus.2 _ hplus.2
    (transverse_shearX c p (-t)) (transverse_shearX c p t)
    (by change p.2 + -t < p.2; linarith)
    (by change p.2 < p.2+t; linarith)

end FiniteCells

end PolygonDissection.RayParityPlane

