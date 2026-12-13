import PolygonDissection.RegularClosedFromSectors
import Mathlib.Tactic.Ring

open Set
namespace PolygonDissection.AffineSectorTransport

noncomputable section
abbrev Plane := ℝ × ℝ
def det (u v : Plane) : ℝ := u.1*v.2-u.2*v.1

def affine (p u v : Plane) (x : Plane) : Plane :=
  (p.1+x.1*u.1+x.2*v.1, p.2+x.1*u.2+x.2*v.2)

def coordinates (p u v : Plane) (z : Plane) : Plane :=
  (((z.1-p.1)*v.2-(z.2-p.2)*v.1)/det u v,
    (u.1*(z.2-p.2)-u.2*(z.1-p.1))/det u v)

/-- Explicit affine coordinates for any pair of independent plane directions. -/
def chart (p u v : Plane) (h : det u v ≠ 0) : Plane ≃ₜ Plane where
  toFun := affine p u v
  invFun := coordinates p u v
  left_inv := by
    intro x
    apply Prod.ext <;> dsimp [affine, coordinates]
    all_goals field_simp [h]; dsimp [det]; ring
  right_inv := by
    intro z
    apply Prod.ext <;> dsimp [affine, coordinates]
    all_goals field_simp [h]; dsimp [det]; ring
  continuous_toFun := by
    exact ((continuous_const.add (continuous_fst.mul continuous_const)).add
      (continuous_snd.mul continuous_const)).prodMk
      ((continuous_const.add (continuous_fst.mul continuous_const)).add
      (continuous_snd.mul continuous_const))
  continuous_invFun := by
    exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
      ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _ |>.prodMk
      (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
      (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _)

/-- The perpendicular direction supplies coordinates in the collinear case. -/
theorem perpendicular_det_pos (u : Plane) (hu : u ≠ 0) :
    0 < det u (-u.2,u.1) := by
  dsimp [det]
  have hx := sq_nonneg u.1
  have hy := sq_nonneg u.2
  have hn : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (Prod.ext h.1 h.2)
  rcases hn with h | h
  · have := sq_pos_of_ne_zero h
    nlinarith
  · have := sq_pos_of_ne_zero h
    nlinarith

/-- Local two-side data transports along any homeomorphism. -/
theorem transport_two_sides {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X ≃ₜ Y) (Γ : Set X) (p : X)
    (hlocal : ∃ U A B : Set X, IsOpen U ∧ p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ Γ = A ∪ B ∧
      U ∩ Γ ⊆ closure A ∧ U ∩ Γ ⊆ closure B) :
    ∃ U A B : Set Y, IsOpen U ∧ F p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ (F '' Γ) = A ∪ B ∧
      U ∩ (F '' Γ) ⊆ closure A ∧ U ∩ (F '' Γ) ⊆ closure B := by
  obtain ⟨U,A,B,hU,hp,hA,hB,he,hclA,hclB⟩ := hlocal
  refine ⟨F '' U,F '' A,F '' B,F.isOpen_image.mpr hU,
    mem_image_of_mem F hp,hA.image F F.continuous.continuousOn,
    hB.image F F.continuous.continuousOn,?_,?_,?_⟩
  · rw [← image_diff F.injective, he, image_union]
  · rw [← image_inter F.injective, ← F.image_closure]
    exact image_mono hclA
  · rw [← image_inter F.injective, ← F.image_closure]
    exact image_mono hclB

/-- The collinear opposite-direction case uses upper and lower rectangles. -/
theorem straight_local_sides (P : Set Plane) {r : ℝ} (hr : 0 < r)
    (hchart : LocalSectors.box r ∩ frontier P =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0}) :
    ∃ U A B : Set Plane, IsOpen U ∧ (0,0) ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  let A : Set Plane := Ioo (-r) r ×ˢ Ioo 0 r
  let B : Set Plane := Ioo (-r) r ×ˢ Ioo (-r) 0
  refine ⟨LocalSectors.box r,A,B,isOpen_Ioo.prod isOpen_Ioo,?_,
    ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo 0 r)).isPreconnected,
    ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected,?_,?_,?_⟩
  · constructor <;> constructor <;> dsimp <;> linarith
  · ext z
    have hh : (z ∈ LocalSectors.box r ∧ z ∈ frontier P) ↔
        (z ∈ LocalSectors.box r ∧ z.2 = 0) := Set.ext_iff.mp hchart z
    simp only [mem_diff, LocalSectors.box, mem_prod, mem_Ioo] at hh ⊢
    change ((_ ∧ _) ∧ _) ↔ (_ ∨ _)
    dsimp [A,B]
    simp only [mem_union, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨hz,hn⟩
      have hne : z.2 ≠ 0 := fun h => hn ((hh.mpr ⟨hz,h⟩).2)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hz.1,hz.2.1,h⟩
      · exact Or.inl ⟨hz.1,h,hz.2.2⟩
    · rintro (⟨hx,hy0,hy1⟩ | ⟨hx,hy0,hy1⟩)
      all_goals refine ⟨⟨hx,?_,?_⟩,?_⟩
      all_goals first | linarith | (intro hf; have := (hh.mp ⟨⟨hx,by linarith,by linarith⟩,hf⟩).2; linarith)
  · rw [hchart]
    dsimp [A]
    rw [closure_prod_eq, closure_Ioo (show -r ≠ r by linarith), closure_Ioo (ne_of_lt hr)]
    rintro z ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩,hz⟩
    constructor <;> constructor <;> dsimp at * <;> linarith
  · rw [hchart]
    dsimp [B]
    rw [closure_prod_eq, closure_Ioo (show -r ≠ r by linarith),
      closure_Ioo (show -r ≠ 0 by linarith)]
    rintro z ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩,hz⟩
    constructor <;> constructor <;> dsimp at * <;> linarith

theorem affine_edgePoint (p u v a b : Plane) (t : ℝ) :
    affine p u v (GeometricSubdivision.edgePoint a b t) =
      GeometricSubdivision.edgePoint (affine p u v a) (affine p u v b) t := by
  apply Prod.ext <;> dsimp [affine,GeometricSubdivision.edgePoint] <;> ring

theorem affine_image_edge (p u v a b : Plane) :
    affine p u v '' LocalPolygonGeometry.edgeSet a b =
      LocalPolygonGeometry.edgeSet (affine p u v a) (affine p u v b) := by
  ext z
  constructor
  · rintro ⟨x,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,(affine_edgePoint p u v a b t).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨GeometricSubdivision.edgePoint a b t,⟨t,ht,rfl⟩,
      affine_edgePoint p u v a b t⟩

theorem box_eq_ball (r : ℝ) : LocalSectors.box r = Metric.ball (0 : Plane) r := by
  ext z
  simp [LocalSectors.box,Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_lt,max_lt_iff]

theorem standard_segments_in_box {r : ℝ} (_hr : 0 < r) (hr1 : r ≤ 1) :
    LocalSectors.box r ∩
      (LocalPolygonGeometry.edgeSet (0,0) (1,0) ∪
       LocalPolygonGeometry.edgeSet (0,0) (0,1)) =
      LocalSectors.box r ∩ LocalSectors.rays := by
  ext z
  constructor
  · rintro ⟨hz,(⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)⟩
    · refine ⟨hz,Or.inr ?_⟩
      simp [GeometricSubdivision.edgePoint,ht.1]
    · refine ⟨hz,Or.inl ?_⟩
      simp [GeometricSubdivision.edgePoint,ht.1]
  · rintro ⟨hz,(⟨hx,hy⟩ | ⟨hy,hx⟩)⟩
    · refine ⟨hz,Or.inr ⟨z.2,⟨hy,?_⟩,?_⟩⟩
      · exact le_trans (le_of_lt hz.2.2) hr1
      · apply Prod.ext <;> simp [GeometricSubdivision.edgePoint,hx]
    · refine ⟨hz,Or.inl ⟨z.1,⟨hx,?_⟩,?_⟩⟩
      · exact le_trans (le_of_lt hz.1.2) hr1
      · apply Prod.ext <;> simp [GeometricSubdivision.edgePoint,hy]

/-- Local side data is obtained from the actual two-segment boundary for any
independent directions. It is transported back to the original plane. -/
theorem independent_segments_local_sides (P : Set Plane) (p u v : Plane)
    (hd : det u v ≠ 0) (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩
      (LocalPolygonGeometry.edgeSet (affine p u v (0,0)) (affine p u v (1,0)) ∪
       LocalPolygonGeometry.edgeSet (affine p u v (0,0)) (affine p u v (0,1)))) :
    ∃ U A B : Set Plane, IsOpen U ∧ p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  let F := chart p u v hd
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hpre : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  obtain ⟨ε,hε,hεN⟩ := Metric.isOpen_iff.mp hpre 0 (by change F (0,0) ∈ N; rw [hF0]; exact hpN)
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε 1)).trans hεN
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ LocalSectors.rays := by
    rw [← standard_segments_in_box hr hr1,← F.preimage_frontier]
    ext z
    have hz : z ∈ LocalSectors.box r → F z ∈ N := fun hz => hbox hz
    apply and_congr_right
    intro hzbox
    have he : F z ∈ frontier P ↔ z ∈
        LocalPolygonGeometry.edgeSet (0,0) (1,0) ∪
        LocalPolygonGeometry.edgeSet (0,0) (0,1) := by
      -- This equivalence is used only within the chosen neighborhood.
      have hn := hz hzbox
      have hh := Set.ext_iff.mp hboundary (F z)
      simp only [mem_inter_iff] at hh
      have himage : F '' (LocalPolygonGeometry.edgeSet (0,0) (1,0) ∪
            LocalPolygonGeometry.edgeSet (0,0) (0,1)) =
            LocalPolygonGeometry.edgeSet (affine p u v (0,0)) (affine p u v (1,0)) ∪
            LocalPolygonGeometry.edgeSet (affine p u v (0,0)) (affine p u v (0,1)) := by
          rw [image_union]
          exact congrArg₂ (· ∪ ·) (affine_image_edge p u v _ _) (affine_image_edge p u v _ _)
      rw [← himage] at hh
      simpa only [hn,true_and,F.injective.mem_set_image] using hh
    exact he
  have hs := LocalSectors.local_sides_of_normalized_boundary (F ⁻¹' P) hr hnorm
  have ht := transport_two_sides F (frontier (F ⁻¹' P)) (0,0) hs
  have hΓ : F '' frontier (F ⁻¹' P) = frontier P := by
    rw [F.image_frontier,Set.image_preimage_eq P F.surjective]
  simpa only [hΓ,hF0] using ht

end
end PolygonDissection.AffineSectorTransport

#print axioms PolygonDissection.AffineSectorTransport.chart

#print axioms PolygonDissection.AffineSectorTransport.perpendicular_det_pos

#print axioms PolygonDissection.AffineSectorTransport.transport_two_sides

#print axioms PolygonDissection.AffineSectorTransport.straight_local_sides

#print axioms PolygonDissection.AffineSectorTransport.affine_edgePoint

#print axioms PolygonDissection.AffineSectorTransport.affine_image_edge

#print axioms PolygonDissection.AffineSectorTransport.box_eq_ball

#print axioms PolygonDissection.AffineSectorTransport.standard_segments_in_box

#print axioms PolygonDissection.AffineSectorTransport.independent_segments_local_sides
