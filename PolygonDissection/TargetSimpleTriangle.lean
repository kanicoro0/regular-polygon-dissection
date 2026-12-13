import PolygonDissection.TargetCornerGeometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-! The three barycentric coordinates describe the actual boundary of
the standard triangle and its three embedded edges. -/
namespace PolygonDissection.TargetSimpleTriangle

open Set ProblemStatement TargetCornerGeometry TargetCornerOwnership
open scoped BigOperators
noncomputable section

private theorem fin_zero (h : 0 < 3) : (⟨0,h⟩ : Fin 3) = 0 := rfl
private theorem fin_one (h : 1 < 3) : (⟨1,h⟩ : Fin 3) = 1 := rfl
private theorem fin_two (h : 2 < 3) : (⟨2,h⟩ : Fin 3) = 2 := rfl

def coord (a : ℝ) (p : Plane) : Fin 3 → ℝ :=
  let t := p.2 / height a
  let s := (p.1 - t * (a/2)) / a
  ![1-s-t,s,t]

theorem sum_coord (a : ℝ) (p : Plane) : ∑ i, coord a p i = 1 := by
  simp [Fin.sum_univ_three, coord] <;> ring

theorem reconstruct (a : ℝ) (ha : 0 < a) (p : Plane) :
    (∑ i, coord a p i • corner a i) = p := by
  have hh := height_pos ha
  apply Prod.ext
  · rw [Fin.sum_univ_three]
    simp [coord, corner, height, Prod.smul_mk]
    field_simp [ha.ne', (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).ne']
    <;> ring
  · rw [Fin.sum_univ_three]
    simp [coord, corner, height, Prod.smul_mk]
    field_simp [ha.ne', (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).ne']
    <;> ring

theorem coord_injective (a : ℝ) (ha : 0 < a) : Function.Injective (coord a) := by
  intro p q h
  calc
    p = ∑ i, coord a p i • corner a i := (reconstruct a ha p).symm
    _ = ∑ i, coord a q i • corner a i := by rw [h]
    _ = q := reconstruct a ha q

theorem mem_iff_coord (a : ℝ) (ha : 0 < a) (p : Plane) :
    p ∈ triangle a ↔ ∀ i, 0 ≤ coord a p i := by
  constructor
  · intro h i
    obtain ⟨r,s,t,hr,hs,ht,hsum,hp1,hp2⟩ := triangle_bary a h
    have ht' : p.2 / height a = t := (div_eq_iff (height_pos ha).ne').mpr hp2
    have hs' : (p.1 - t * (a/2)) / a = s := by
      apply (div_eq_iff ha.ne').mpr
      rw [hp1]
      ring
    fin_cases i <;> simp [coord, ht', hs'] <;> linarith
  · intro h
    rw [← reconstruct a ha p]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h i) (sum_coord a p)
      (fun i _ => corner_mem a i)

theorem coord_corner (a : ℝ) (ha : 0 < a) (i j : Fin 3) :
    coord a (corner a i) j = if i = j then 1 else 0 := by
  have hs := (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).ne'
  fin_cases i <;> fin_cases j <;> norm_num [coord, corner, height] <;>
    field_simp [ha.ne', hs] <;> ring

theorem coord_segment (a : ℝ) (p q : Plane) (t : ℝ) (i : Fin 3) :
    coord a ((1-t) • p + t • q) i = (1-t) * coord a p i + t * coord a q i := by
  fin_cases i <;> simp [coord, div_eq_mul_inv] <;> ring

theorem continuous_coord (a : ℝ) (i : Fin 3) : Continuous (fun p => coord a p i) := by
  fin_cases i <;> simp [coord] <;> fun_prop

private theorem not_interior_of_steps (s : Set Plane) (p q : Plane)
    (h : ∀ t : ℝ, 0 < t → p + t • q ∉ s) : p ∉ interior s := by
  intro hp
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let t := e / (‖q‖ + 1)
  have ht : 0 < t := div_pos he (by positivity)
  have hmul : t * (‖q‖ + 1) = e := div_mul_cancel₀ _ (by positivity)
  apply h t ht
  apply hball
  change dist (p + t • q) p < e
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  linarith

theorem zero_coord_not_interior (a : ℝ) (ha : 0 < a) (p : Plane)
    (i : Fin 3) (hi : coord a p i = 0) : p ∉ interior (triangle a) := by
  fin_cases i
  · apply not_interior_of_steps _ p (1,0)
    intro t ht h
    change coord a p 0 = 0 at hi
    have H := (mem_iff_coord a ha _).mp h 0
    have he : coord a (p + t • ((1 : ℝ), (0 : ℝ))) 0 = coord a p 0 - t/a := by
      simp [coord, div_eq_mul_inv]
      ring
    rw [he,hi] at H
    linarith [div_pos ht ha]
  · apply not_interior_of_steps _ p (-1,0)
    intro t ht h
    change coord a p 1 = 0 at hi
    have H := (mem_iff_coord a ha _).mp h 1
    have he : coord a (p + t • ((-1 : ℝ), (0 : ℝ))) 1 = coord a p 1 - t/a := by
      simp [coord, div_eq_mul_inv]
      ring
    rw [he,hi] at H
    linarith [div_pos ht ha]
  · apply not_interior_of_steps _ p (0,-1)
    intro t ht h
    change coord a p 2 = 0 at hi
    have H := (mem_iff_coord a ha _).mp h 2
    have he : coord a (p + t • ((0 : ℝ), (-1 : ℝ))) 2 = coord a p 2 - t/height a := by
      simp [coord, div_eq_mul_inv]
      ring
    rw [he,hi] at H
    linarith [div_pos ht (height_pos ha)]

theorem all_pos_interior (a : ℝ) (ha : 0 < a) (p : Plane)
    (h : ∀ i, 0 < coord a p i) : p ∈ interior (triangle a) := by
  let U : Set Plane := {x | 0 < coord a x 0 ∧ 0 < coord a x 1 ∧ 0 < coord a x 2}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const (continuous_coord a 0)).inter
      ((isOpen_lt continuous_const (continuous_coord a 1)).inter
        (isOpen_lt continuous_const (continuous_coord a 2)))
  have hs : U ⊆ triangle a := by
    intro x hx
    apply (mem_iff_coord a ha x).mpr
    intro i
    fin_cases i
    · exact hx.1.le
    · exact hx.2.1.le
    · exact hx.2.2.le
  exact interior_maximal hs ho ⟨h 0,h 1,h 2⟩

private theorem compact_triangle (a : ℝ) : IsCompact (triangle a) := by
  unfold triangle
  exact ((finite_singleton _).insert _ |>.insert _).isCompact_convexHull

theorem frontier_iff_coord (a : ℝ) (ha : 0 < a) (p : Plane) :
    p ∈ frontier (triangle a) ↔ p ∈ triangle a ∧ ∃ i, coord a p i = 0 := by
  rw [(compact_triangle a).isClosed.frontier_eq]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨hp,?_⟩
    by_contra h
    push_neg at h
    exact hn (all_pos_interior a ha p (fun i =>
      lt_of_le_of_ne ((mem_iff_coord a ha p).mp hp i) (h i).symm))
  · rintro ⟨hp,i,hi⟩
    exact ⟨hp,zero_coord_not_interior a ha p i hi⟩

theorem edge_iff_coord (a : ℝ) (ha : 0 < a) (i : Fin 3) (p : Plane) :
    p ∈ edge (corner a) i ↔ p ∈ triangle a ∧ coord a p (next (next i)) = 0 := by
  constructor
  · intro hp
    refine ⟨(convex_convexHull ℝ _).segment_subset (corner_mem a i)
      (corner_mem a (next i)) hp,?_⟩
    unfold edge at hp
    rw [segment_eq_image] at hp
    obtain ⟨t,_,rfl⟩ := hp
    rw [coord_segment, coord_corner a ha, coord_corner a ha]
    fin_cases i <;> norm_num [next]
  · rintro ⟨hp,hzero⟩
    have hnp := (mem_iff_coord a ha p).mp hp
    have hsum := sum_coord a p
    let t := coord a p (next i)
    have ht : t ≤ 1 := by
      have h := hnp i
      rw [Fin.sum_univ_three] at hsum
      dsimp only [t]
      fin_cases i <;> simp [next] at hzero h ⊢ <;> linarith
    unfold edge
    rw [segment_eq_image]
    refine ⟨t,⟨hnp _,ht⟩,?_⟩
    apply coord_injective a ha
    funext j
    rw [coord_segment, coord_corner a ha, coord_corner a ha]
    rw [Fin.sum_univ_three] at hsum
    dsimp only [t]
    fin_cases i <;> fin_cases j <;> norm_num [next, Fin.ext_iff, fin_zero, fin_one, fin_two] at hzero ⊢ <;> linarith

theorem simple_triangle (a : ℝ) (ha : 0 < a) : SimplePolygon (triangle a) := by
  classical
  refine ⟨compact_triangle a,?_,3,by decide,corner a,?_,?_,?_⟩
  · let p : Plane := (a/2,height a/3)
    refine ⟨p,all_pos_interior a ha p ?_⟩
    have h : height a ≠ 0 := (height_pos ha).ne'
    have ht : (height a / 3) / height a = (1/3 : ℝ) := by field_simp [h] <;> ring
    have hs : (a/2 - (1/3 : ℝ) * (a/2)) / a = 1/3 := by field_simp [ha.ne'] <;> ring
    intro i
    fin_cases i <;> norm_num [coord, p, ht, hs]
  · intro i j h
    by_cases hij : i = j
    · exact hij
    exfalso
    have hji : j ≠ i := Ne.symm hij
    have he : coord a (corner a i) i = coord a (corner a j) i := congrArg (fun p => coord a p i) h
    simp [coord_corner a ha, hji] at he
  · ext p
    rw [frontier_iff_coord a ha, mem_iUnion]
    simp_rw [edge_iff_coord a ha]
    constructor
    · rintro ⟨hp,i,hi⟩
      fin_cases i
      · exact ⟨1,hp,hi⟩
      · exact ⟨2,hp,hi⟩
      · exact ⟨0,hp,hi⟩
    · rintro ⟨i,hp,hi⟩
      exact ⟨hp,_,hi⟩
  · intro i j hne p hp
    obtain ⟨ht,hi⟩ := (edge_iff_coord a ha i p).mp hp.1
    have hj := ((edge_iff_coord a ha j p).mp hp.2).2
    have hsum := sum_coord a p
    rw [Fin.sum_univ_three] at hsum
    have hvertex (k : Fin 3) (hk : coord a p k = 1) : p = corner a k := by
      have hn := (mem_iff_coord a ha p).mp ht
      apply coord_injective a ha
      funext r
      rw [coord_corner a ha]
      have h0 := hn 0
      have h1 := hn 1
      have h2 := hn 2
      fin_cases k <;> fin_cases r <;>
        norm_num [Fin.ext_iff, fin_zero, fin_one, fin_two] at hk ⊢ <;> linarith
    fin_cases i <;> fin_cases j <;>
      norm_num [next, fin_zero, fin_one, fin_two] at hne hi hj ⊢
    · exact ⟨Or.inr (hvertex 1 (by linarith)), Or.inl (hvertex 1 (by linarith))⟩
    · exact ⟨Or.inl (hvertex 0 (by linarith)), Or.inr (hvertex 0 (by linarith))⟩
    · exact ⟨Or.inl (hvertex 1 (by linarith)), Or.inr (hvertex 1 (by linarith))⟩
    · exact ⟨Or.inr (hvertex 2 (by linarith)), Or.inl (hvertex 2 (by linarith))⟩
    · exact ⟨Or.inr (hvertex 0 (by linarith)), Or.inl (hvertex 0 (by linarith))⟩
    · exact ⟨Or.inl (hvertex 2 (by linarith)), Or.inr (hvertex 2 (by linarith))⟩

end
end PolygonDissection.TargetSimpleTriangle

#print axioms PolygonDissection.TargetSimpleTriangle.simple_triangle
