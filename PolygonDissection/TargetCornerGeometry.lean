import PolygonDissection.CellKernelMarking
import PolygonDissection.TargetCornerOwnership

/-! Standard target vertices are genuine extreme boundary points.
This connects the concrete target geometry to arbitrary raw witnesses,
without minimizing the raw polygon representation. Unbuilt draft. -/
open Set
namespace PolygonDissection.TargetCornerGeometry
open ProblemStatement TargetCornerOwnership CellKernelMarking
open GeometricSubdivision

noncomputable section

def height (a : ℝ) : ℝ := Real.sqrt 3*a/2

def Bary (a : ℝ) (p : Plane) : Prop :=
  ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r+s+t=1 ∧
    p.1 = s*a+t*(a/2) ∧ p.2 = t*height a

/-- The direct barycentric containment uses only convexHull_min.
The same three coefficients can later be transported by each rigid
motion, so no separate acute-cone representation is needed. -/
theorem triangle_bary (a : ℝ) {p : Plane} (hp : p ∈ triangle a) :
    Bary a p := by
  let B : Set Plane := {x | Bary a x}
  have hconv : Convex ℝ B := by
    intro x hx y hy u w hu hw huw
    obtain ⟨r,s,t,hr,hs,ht,hsum,hx1,hx2⟩ := hx
    obtain ⟨r',s',t',hr',hs',ht',hsum',hy1,hy2⟩ := hy
    refine ⟨u*r+w*r',u*s+w*s',u*t+w*t',
      add_nonneg (mul_nonneg hu hr) (mul_nonneg hw hr'),
      add_nonneg (mul_nonneg hu hs) (mul_nonneg hw hs'),
      add_nonneg (mul_nonneg hu ht) (mul_nonneg hw ht'),?_,?_,?_⟩
    · calc
        _ = u*(r+s+t)+w*(r'+s'+t') := by ring
        _ = 1 := by rw [hsum,hsum']; linarith
    · change u*x.1+w*y.1 = _
      rw [hx1,hy1]
      ring
    · change u*x.2+w*y.2 = _
      rw [hx2,hy2]
      ring
  have hsub : ({(0,0),(a,0),(a/2,Real.sqrt 3*a/2)} : Set Plane) ⊆ B := by
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with h|h|h
    · subst x
      exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp,by simp⟩
    · subst x
      exact ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp,by simp⟩
    · subst x
      exact ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by simp,by simp [height]⟩
  exact convexHull_min hsub hconv hp

theorem height_pos {a : ℝ} (ha : 0 < a) : 0 < height a := by
  unfold height
  exact div_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) ha) (by norm_num)

theorem triangle_bounds {a : ℝ} (ha : 0 < a) {p : Plane} (hp : p ∈ triangle a) :
    0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ height a ∧
      (p.2 = height a → p.1 = a/2) := by
  obtain ⟨r,s,t,hr,hs,ht,hsum,hx,hy⟩ := triangle_bary a hp
  have hh := height_pos ha
  have htle : t ≤ 1 := by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hx]
    positivity
  · rw [hx]
    nlinarith [mul_nonneg ha.le hr,mul_nonneg ha.le ht,
      congrArg (fun x : ℝ => x*a) hsum]
  · rw [hy]
    positivity
  · rw [hy]
    simpa using mul_le_mul_of_nonneg_right htle hh.le
  · intro he
    have ht1 : t = 1 := by
      have htprod : t*height a = height a := hy.symm.trans he
      have hprod : (t-1)*height a = 0 := by
        calc
          _ = t*height a-height a := by ring
          _ = 0 := sub_eq_zero.mpr htprod
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hh.ne')
    have hs0 : s=0 := by linarith
    rw [hx,hs0,ht1]
    ring

theorem triangle_corner_extreme {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    StrictExtreme (triangle a) (corner a i) := by
  intro p hp q hq u hu0 hu1 he
  have hpb := triangle_bounds ha hp
  have hqb := triangle_bounds ha hq
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change p.1+u*(q.1-p.1) = (corner a i).1 at hx
  change p.2+u*(q.2-p.2) = (corner a i).2 at hy
  fin_cases i
  · apply Prod.ext
    · exact scalar_extreme a p.1 q.1 _ u ⟨hpb.1,hpb.2.1⟩ ⟨hqb.1,hqb.2.1⟩
        (Or.inl (by simp [corner])) ⟨hu0,hu1⟩ hx
    · exact scalar_extreme (height a) p.2 q.2 _ u ⟨hpb.2.2.1,hpb.2.2.2.1⟩
        ⟨hqb.2.2.1,hqb.2.2.2.1⟩ (Or.inl (by simp [corner])) ⟨hu0,hu1⟩ hy
  · apply Prod.ext
    · exact scalar_extreme a p.1 q.1 _ u ⟨hpb.1,hpb.2.1⟩ ⟨hqb.1,hqb.2.1⟩
        (Or.inr (by simp [corner])) ⟨hu0,hu1⟩ hx
    · exact scalar_extreme (height a) p.2 q.2 _ u ⟨hpb.2.2.1,hpb.2.2.2.1⟩
        ⟨hqb.2.2.1,hqb.2.2.2.1⟩ (Or.inl (by simp [corner])) ⟨hu0,hu1⟩ hy
  · have htop : p.2 = (corner a (2 : Fin 3)).2 :=
      scalar_extreme (height a) p.2 q.2 _ u ⟨hpb.2.2.1,hpb.2.2.2.1⟩
        ⟨hqb.2.2.1,hqb.2.2.2.1⟩ (Or.inr (by simp [corner,height])) ⟨hu0,hu1⟩ hy
    have htop' : p.2 = height a := by simpa [corner,height] using htop
    apply Prod.ext
    · simpa [corner] using hpb.2.2.2.2 htop'
    · exact htop

/-- No point attaining a lower or upper vertical support bound can be
interior, by a single explicit point of every metric ball. -/
theorem support_frontier (X : Set Plane) (p : Plane) (hp : p ∈ X)
    (h : (∀ x ∈ X, p.2 ≤ x.2) ∨ (∀ x ∈ X, x.2 ≤ p.2)) :
    p ∈ frontier X := by
  change p ∈ closure X ∧ p ∉ interior X
  refine ⟨subset_closure hp,?_⟩
  intro hi
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hi
  rcases h with hlo|hhi
  · let z : Plane := (p.1,p.2-e/2)
    have hz : z ∈ Metric.ball p e := by
      rw [Metric.mem_ball,Prod.dist_eq]
      change max (dist p.1 p.1) (dist (p.2-e/2) p.2) < e
      rw [dist_self,Real.dist_eq]
      have hh : p.2-e/2-p.2 = -(e/2) := by ring
      rw [hh,abs_neg,abs_of_pos (by linarith : 0 < e/2)]
      exact max_lt_iff.mpr ⟨by linarith,by linarith⟩
    have hbound := hlo z (interior_subset (hball hz))
    change p.2 ≤ p.2-e/2 at hbound
    linarith
  · let z : Plane := (p.1,p.2+e/2)
    have hz : z ∈ Metric.ball p e := by
      rw [Metric.mem_ball,Prod.dist_eq]
      change max (dist p.1 p.1) (dist (p.2+e/2) p.2) < e
      rw [dist_self,Real.dist_eq]
      have hh : p.2+e/2-p.2 = e/2 := by ring
      rw [hh,abs_of_pos (by linarith : 0 < e/2)]
      exact max_lt_iff.mpr ⟨by linarith,by linarith⟩
    have hbound := hhi z (interior_subset (hball hz))
    change p.2+e/2 ≤ p.2 at hbound
    linarith

theorem triangle_corner_frontier {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    corner a i ∈ frontier (triangle a) := by
  apply support_frontier _ _ (corner_mem a i)
  fin_cases i
  · left
    intro p hp
    simpa [corner] using (triangle_bounds ha hp).2.2.1
  · left
    intro p hp
    simpa [corner] using (triangle_bounds ha hp).2.2.1
  · right
    intro p hp
    simpa [corner,height] using (triangle_bounds ha hp).2.2.2.1

theorem square_corner_frontier {s : ℝ} (hs : 0 ≤ s) (p : Plane)
    (hx : p.1=0 ∨ p.1=s) (hy : p.2=0 ∨ p.2=s) :
    p ∈ frontier (square s) := by
  have hp : p ∈ square s := by
    change 0 ≤ p.1 ∧ p.1 ≤ s ∧ 0 ≤ p.2 ∧ p.2 ≤ s
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy,hs]
  apply support_frontier _ _ hp
  rcases hy with h|h
  · left
    intro x hx
    rw [h]
    exact hx.2.2.1
  · right
    intro x hx
    rw [h]
    exact hx.2.2.2

end
end PolygonDissection.TargetCornerGeometry
