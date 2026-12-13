import PolygonDissection.LineBoundaryTransport

open Set
namespace PolygonDissection.TwoSegmentLocalSides
open LocalPolygonGeometry AffineSectorTransport LineBoundaryTransport
noncomputable section

/-- Local two-sidedness follows from two nondegenerate segments meeting only
at their common endpoint. All direction cases are handled inside the proof. -/
theorem two_segments_local_sides (P : Set Plane) (p a b : Plane)
    (hpa : a ≠ p) (hpb : b ≠ p)
    (hinter : edgeSet p a ∩ edgeSet p b ⊆ {p})
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩ (edgeSet p a ∪ edgeSet p b)) :
    ∃ U A B : Set Plane, IsOpen U ∧ p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  let u : Plane := (b.1-p.1,b.2-p.2)
  let v : Plane := (a.1-p.1,a.2-p.2)
  have h0 : affine p u v (0,0) = p := by ext <;> simp [affine]
  have h1 : affine p u v (1,0) = b := by ext <;> simp [affine,u]
  have h2 : affine p u v (0,1) = a := by ext <;> simp [affine,v]
  by_cases hd : det u v ≠ 0
  · apply independent_segments_local_sides P p u v hd N hN hpN
    simpa only [h0,h1,h2,union_comm] using hboundary
  have hd0 : det u v = 0 := not_ne_iff.mp hd
  let Ju : Plane := (-u.2,u.1)
  have hu : u ≠ 0 := by
    intro h
    apply hpb
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u] at hx hy <;> linarith
  let F := chart p u Ju (ne_of_gt (perpendicular_det_pos u hu))
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hF1 : F (1,0) = b := by ext <;> simp [F,chart,affine,u]
  have hay : (F.symm a).2 = 0 := by
    change det u v / det u Ju = 0
    rw [hd0,zero_div]
  let s := (F.symm a).1
  have hFa : F (s,0) = a := by
    have he : (s,0) = F.symm a := Prod.ext rfl hay.symm
    rw [he,F.apply_symm_apply]
  have hs0 : s ≠ 0 := by
    intro hs
    apply hpa
    rw [← hFa,hs,hF0]
  have himage (c d : Plane) : F '' edgeSet c d = edgeSet (F c) (F d) :=
    affine_image_edge p u Ju c d
  have hs : s < 0 := by
    by_contra hn
    have hsp : 0 < s := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hs0)
    let t := min s 1 / 2
    have ht0 : 0 < t := by dsimp [t]; exact half_pos (lt_min hsp zero_lt_one)
    have hts : t < s := by
      have := min_le_left s 1
      dsimp [t]; linarith [lt_min hsp zero_lt_one]
    have ht1 : t < 1 := by
      have := min_le_right s 1
      dsimp [t]; linarith [lt_min hsp zero_lt_one]
    have hA : F (t,0) ∈ edgeSet p a := by
      rw [← hF0,← hFa,← himage]
      apply mem_image_of_mem
      rw [horizontal_segment 0 s hsp]
      exact ⟨⟨ht0.le,hts.le⟩,rfl⟩
    have hB : F (t,0) ∈ edgeSet p b := by
      rw [← hF0,← hF1,← himage]
      apply mem_image_of_mem
      rw [horizontal_segment 0 1 zero_lt_one]
      exact ⟨⟨ht0.le,ht1.le⟩,rfl⟩
    have he : F (t,0) = p := hinter ⟨hA,hB⟩
    have he0 : ((t,0) : Plane) = (0,0) := F.injective (he.trans hF0.symm)
    exact (ne_of_gt ht0) (congrArg Prod.fst he0)
  have hseg : F '' (Icc s 1 ×ˢ ({0} : Set ℝ)) = edgeSet p a ∪ edgeSet p b := by
    rw [← horizontal_split hs zero_lt_one,image_union,himage,himage,hFa,hF0,hF1]
    rw [edge_symmetric a p]
  have result := line_interval_local_sides P F N hN (by simpa only [hF0] using hpN)
    s 1 hs zero_lt_one (by simpa only [hseg] using hboundary)
  simpa only [hF0] using result

end
end PolygonDissection.TwoSegmentLocalSides

#print axioms PolygonDissection.TwoSegmentLocalSides.two_segments_local_sides
