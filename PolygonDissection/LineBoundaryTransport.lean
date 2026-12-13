import PolygonDissection.AffineSectorTransport

open Set
namespace PolygonDissection.LineBoundaryTransport
open LocalPolygonGeometry AffineSectorTransport
noncomputable section

theorem horizontal_segment (L R : ℝ) (h : L < R) :
    edgeSet (L,0) (R,0) = Icc L R ×ˢ ({0} : Set ℝ) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h0 := mul_nonneg ht.1 (sub_nonneg.mpr (le_of_lt h))
    have h1 := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr (le_of_lt h))
    constructor
    · constructor <;> dsimp [GeometricSubdivision.edgePoint] <;> linarith
    · simp [GeometricSubdivision.edgePoint]
  · rintro ⟨hz,hzero⟩
    have hy : z.2 = 0 := hzero
    let t := (z.1-L)/(R-L)
    have hd : 0 < R-L := sub_pos.mpr h
    refine ⟨t,⟨div_nonneg (sub_nonneg.mpr hz.1) (le_of_lt hd), ?_⟩,?_⟩
    · exact (div_le_one hd).mpr (sub_le_sub_right hz.2 L)
    · apply Prod.ext
      · dsimp [t,GeometricSubdivision.edgePoint]
        field_simp [ne_of_gt hd]
      · simp [GeometricSubdivision.edgePoint,hy]

theorem edge_symmetric (a b : Plane) : edgeSet a b = edgeSet b a := by
  have h : ∀ a b : Plane, edgeSet a b ⊆ edgeSet b a := by
    intro a b z hz
    obtain ⟨t,ht,rfl⟩ := hz
    refine ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
    apply Prod.ext <;> dsimp [GeometricSubdivision.edgePoint] <;> ring
  exact Set.Subset.antisymm (h a b) (h b a)

theorem horizontal_split {L R : ℝ} (hL : L < 0) (hR : 0 < R) :
    edgeSet (L,0) (0,0) ∪ edgeSet (0,0) (R,0) = Icc L R ×ˢ ({0} : Set ℝ) := by
  rw [horizontal_segment L 0 hL,horizontal_segment 0 R hR]
  ext z
  simp only [mem_union,mem_prod,mem_Icc,mem_singleton_iff]
  constructor
  · rintro (⟨⟨hl,hz⟩,hy⟩ | ⟨⟨hz,hr⟩,hy⟩)
    · exact ⟨⟨hl,le_trans hz hR.le⟩,hy⟩
    · exact ⟨⟨le_trans hL.le hz,hr⟩,hy⟩
  · rintro ⟨⟨hl,hr⟩,hy⟩
    rcases le_total z.1 0 with hz | hz
    · exact Or.inl ⟨⟨hl,hz⟩,hy⟩
    · exact Or.inr ⟨⟨hz,hr⟩,hy⟩

theorem interval_in_box {L R r : ℝ} (hL : r ≤ -L) (hR : r ≤ R) :
    LocalSectors.box r ∩ (Icc L R ×ˢ ({0} : Set ℝ)) =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0} := by
  ext z
  constructor
  · exact fun ⟨hz,_,hy⟩ => ⟨hz,hy⟩
  · rintro ⟨hz,hy⟩
    refine ⟨hz,⟨?_,?_⟩,hy⟩
    · have := hz.1.1; linarith
    · exact (le_of_lt hz.1.2).trans hR

/-- A single interval crossing the origin covers both flat vertices and points
in edge interiors. Its local sides are transported to the original plane. -/
theorem line_interval_local_sides (P : Set Plane) (F : Plane ≃ₜ Plane)
    (N : Set Plane) (hN : IsOpen N) (hpN : F (0,0) ∈ N)
    (L R : ℝ) (hL : L < 0) (hR : 0 < R)
    (hboundary : N ∩ frontier P = N ∩ F '' (Icc L R ×ˢ ({0} : Set ℝ))) :
    ∃ U A B : Set Plane, IsOpen U ∧ F (0,0) ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  have hopen : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  obtain ⟨ε,hε,hεN⟩ := Metric.isOpen_iff.mp hopen (0,0) hpN
  let r := min ε (min (-L) R)
  have hr : 0 < r := lt_min hε (lt_min (neg_pos.mpr hL) hR)
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε _)).trans hεN
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0} := by
    rw [← interval_in_box ((min_le_right ε _).trans (min_le_left (-L) R))
      ((min_le_right ε _).trans (min_le_right (-L) R)),← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hn : F z ∈ N := hbox hz
    have he := Set.ext_iff.mp hboundary (F z)
    simpa only [mem_inter_iff,hn,true_and,mem_preimage,F.injective.mem_set_image] using he
  have hs := straight_local_sides (F ⁻¹' P) hr hnorm
  have ht := transport_two_sides F (frontier (F ⁻¹' P)) (0,0) hs
  have hΓ : F '' frontier (F ⁻¹' P) = frontier P := by
    rw [F.image_frontier,image_preimage_eq P F.surjective]
  simpa only [hΓ] using ht

/-- A point strictly between the endpoints uses one horizontal interval in its
perpendicular affine chart. No separate edge-splitting construction is needed. -/
theorem interior_edge_local_sides (P : Set Plane) (a b p : Plane)
    (hab : a ≠ b) (hp : p ∈ edgeSet a b) (hpa : p ≠ a) (hpb : p ≠ b)
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩ edgeSet a b) :
    ∃ U A B : Set Plane, IsOpen U ∧ p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  obtain ⟨t,ht,he⟩ := hp
  have ht0 : 0 < t := by
    by_contra h
    have hz : t = 0 := le_antisymm (le_of_not_gt h) ht.1
    apply hpa
    rw [← he,hz]
    simp [GeometricSubdivision.edgePoint]
  have ht1 : t < 1 := by
    by_contra h
    have hz : t = 1 := le_antisymm ht.2 (le_of_not_gt h)
    apply hpb
    rw [← he,hz]
    simp [GeometricSubdivision.edgePoint]
  let u : Plane := (b.1-a.1,b.2-a.2)
  let Ju : Plane := (-u.2,u.1)
  have hu : u ≠ 0 := by
    intro h
    apply hab
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u] at hx hy <;> linarith
  let F := chart p u Ju (ne_of_gt (perpendicular_det_pos u hu))
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hFa : F (-t,0) = a := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju]
    all_goals rw [← he]; dsimp [GeometricSubdivision.edgePoint]; ring
  have hFb : F (1-t,0) = b := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju]
    all_goals rw [← he]; dsimp [GeometricSubdivision.edgePoint]; ring
  have hseg : F '' (Icc (-t) (1-t) ×ˢ ({0} : Set ℝ)) = edgeSet a b := by
    rw [← horizontal_segment (-t) (1-t) (by linarith)]
    change affine p u Ju '' edgeSet (-t,0) (1-t,0) = _
    rw [affine_image_edge]
    change edgeSet (F (-t,0)) (F (1-t,0)) = _
    rw [hFa,hFb]
  have result := line_interval_local_sides P F N hN (by simpa only [hF0] using hpN)
    (-t) (1-t) (by linarith) (by linarith) (by simpa only [hseg] using hboundary)
  simpa only [hF0] using result

end
end PolygonDissection.LineBoundaryTransport

#print axioms PolygonDissection.LineBoundaryTransport.horizontal_segment

#print axioms PolygonDissection.LineBoundaryTransport.edge_symmetric

#print axioms PolygonDissection.LineBoundaryTransport.horizontal_split

#print axioms PolygonDissection.LineBoundaryTransport.interval_in_box

#print axioms PolygonDissection.LineBoundaryTransport.line_interval_local_sides

#print axioms PolygonDissection.LineBoundaryTransport.interior_edge_local_sides
