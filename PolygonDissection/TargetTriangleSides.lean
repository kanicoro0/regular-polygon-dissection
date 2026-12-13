import PolygonDissection.TargetSideSupport

/-! The three affine support constraints of the actual triangle.
Reuse the verified barycentric containment and convex_target_right.
No change to the exterior numbering. Draft. -/
namespace PolygonDissection.TargetTriangleSides
open Set GeometricSubdivision AffineSectorTransport CellOrientation
open ProblemStatement (triangle)
open TargetCornerGeometry TargetCornerOwnership TargetSideSupport
noncomputable section

def leftSlack (p : Plane) : ℝ := Real.sqrt 3*p.1-p.2
def rightSlack (a : ℝ) (p : Plane) : ℝ := Real.sqrt 3*(a-p.1)-p.2

theorem bary_mem (a : ℝ) (p : Plane) (h : Bary a p) : p∈triangle a := by
  obtain ⟨r,s,t,hr,hs,ht,hsum,hx,hy⟩ := h
  have hc : Convex ℝ (triangle a) := convex_convexHull ℝ _
  have h0 := corner_mem a (0 : Fin 3)
  have h1 := corner_mem a (1 : Fin 3)
  have h2 := corner_mem a (2 : Fin 3)
  change (0,0) ∈ triangle a at h0
  change (a,0) ∈ triangle a at h1
  change (a/2,height a) ∈ triangle a at h2
  by_cases hz : r+s=0
  · have hr0 : r=0 := by linarith
    have hs0 : s=0 := by linarith
    have ht1 : t=1 := by linarith
    have hp : p=(a/2,height a) := by
      apply Prod.ext <;> simp [hx,hy,hs0,ht1]
    rw [hp]
    exact h2
  · have hpos : 0<r+s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm hz)
    have hdiv : r/(r+s)+s/(r+s)=1 := by
      rw [← add_div,div_self hz]
    have hbase := hc h0 h1 (div_nonneg hr hpos.le)
      (div_nonneg hs hpos.le) hdiv
    have hmix := hc hbase h2 (add_nonneg hr hs) ht (by linarith)
    have he : (r+s) • ((r/(r+s)) • ((0,0):Plane)+(s/(r+s)) • ((a,0):Plane))+
        t • ((a/2,height a):Plane)=p := by
      apply Prod.ext
      · change (r+s)*(r/(r+s)*0+s/(r+s)*a)+t*(a/2)=p.1
        rw [hx]
        field_simp [hz] <;> ring
      · change (r+s)*(r/(r+s)*0+s/(r+s)*0)+t*height a=p.2
        rw [hy]
        ring
    rwa [he] at hmix

theorem mem_iff_slacks (a : ℝ) (ha : 0<a) (p : Plane) :
    p∈triangle a ↔ 0≤p.2 ∧ 0≤leftSlack p ∧ 0≤rightSlack a p := by
  have hk : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro hp
    obtain ⟨r,s,t,hr,hs,ht,hsum,hx,hy⟩ := triangle_bary a hp
    refine ⟨?_,?_,?_⟩
    · rw [hy]
      exact mul_nonneg ht (height_pos ha).le
    · unfold leftSlack
      rw [hx,hy]
      unfold height
      nlinarith [mul_nonneg hk.le (mul_nonneg hs ha.le)]
    · unfold rightSlack
      rw [hx,hy]
      unfold height
      have he : a-(s*a+t*(a/2))=r*a+t*(a/2) := by
        nlinarith [congrArg (fun x : ℝ => x*a) hsum]
      rw [he]
      nlinarith [mul_nonneg hk.le (mul_nonneg hr ha.le)]
  · rintro ⟨hy,hl,hr⟩
    let k := Real.sqrt 3
    let r := rightSlack a p/(k*a)
    let s := leftSlack p/(k*a)
    let t := p.2/height a
    have hka : k*a≠0 := (mul_pos hk ha).ne'
    have hh := height_pos ha
    apply bary_mem
    refine ⟨r,s,t,div_nonneg hr (mul_nonneg hk.le ha.le),
      div_nonneg hl (mul_nonneg hk.le ha.le),div_nonneg hy hh.le,?_,?_,?_⟩
    · dsimp [r,s,t,rightSlack,leftSlack,height,k]
      field_simp [hk.ne',ha.ne'] <;> ring
    · dsimp [s,t,leftSlack,height,k]
      field_simp [hk.ne',ha.ne'] <;> ring
    · dsimp [t]
      exact (div_mul_cancel₀ _ hh.ne').symm

theorem triangle_closed (a : ℝ) (ha : 0<a) : IsClosed (triangle a) := by
  have he : triangle a={p | 0≤p.2 ∧ 0≤leftSlack p ∧ 0≤rightSlack a p} :=
    Set.ext (mem_iff_slacks a ha)
  rw [he]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_const ((continuous_const.mul continuous_fst).sub continuous_snd)).inter
      (isClosed_le continuous_const ((continuous_const.mul
        (continuous_const.sub continuous_fst)).sub continuous_snd)))

theorem frontier_slack (a : ℝ) (ha : 0<a) (p : Plane)
    (hp : p∈frontier (triangle a)) :
    p.2=0 ∨ leftSlack p=0 ∨ rightSlack a p=0 := by
  rw [(triangle_closed a ha).frontier_eq] at hp
  have hm := (mem_iff_slacks a ha p).mp hp.1
  by_contra hn
  push_neg at hn
  let U : Set Plane := {x | 0<x.2 ∧ 0<leftSlack x ∧ 0<rightSlack a x}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_const ((continuous_const.mul continuous_fst).sub continuous_snd)).inter
        (isOpen_lt continuous_const ((continuous_const.mul
          (continuous_const.sub continuous_fst)).sub continuous_snd)))
  have hsub : U⊆triangle a := fun x hx =>
    (mem_iff_slacks a ha x).mpr ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩
  exact hp.2 (interior_maximal hsub hU
    ⟨lt_of_le_of_ne hm.1 hn.1.symm,lt_of_le_of_ne hm.2.1 hn.2.1.symm,
      lt_of_le_of_ne hm.2.2 hn.2.2.symm⟩)

theorem midpoint_side (a : ℝ) (ha : 0<a) (p q : Plane)
    (hp : p∈triangle a) (hq : q∈triangle a)
    (hm : edgePoint p q (1/2)∈frontier (triangle a)) :
    (p.2=0 ∧ q.2=0) ∨ (leftSlack p=0 ∧ leftSlack q=0) ∨
      (rightSlack a p=0 ∧ rightSlack a q=0) := by
  have h1 := (mem_iff_slacks a ha p).mp hp
  have h2 := (mem_iff_slacks a ha q).mp hq
  rcases frontier_slack a ha _ hm with h|h|h
  · left
    change p.2+(1/2:ℝ)*(q.2-p.2)=0 at h
    exact ⟨by linarith [h1.1,h2.1],by linarith [h1.1,h2.1]⟩
  · right; left
    have he : leftSlack (edgePoint p q (1/2))=(leftSlack p+leftSlack q)/2 := by
      unfold leftSlack edgePoint
      ring
    rw [he] at h
    exact ⟨by linarith [h1.2.1,h2.2.1],by linarith [h1.2.1,h2.2.1]⟩
  · right; right
    have he : rightSlack a (edgePoint p q (1/2))=
        (rightSlack a p+rightSlack a q)/2 := by
      unfold rightSlack edgePoint
      ring
    rw [he] at h
    exact ⟨by linarith [h1.2.2,h2.2.2],by linarith [h1.2.2,h2.2.2]⟩

/-- Clockwise travel on the three genuine sides. -/
def CWStep (a : ℝ) (p q : Plane) : Prop :=
    (p.2=0 ∧ q.2=0 ∧ q.1<p.1) ∨
    (leftSlack p=0 ∧ leftSlack q=0 ∧ p.1<q.1) ∨
    (rightSlack a p=0 ∧ rightSlack a q=0 ∧ p.1<q.1)

theorem clockwise (a : ℝ) (ha : 0<a) (p q : Plane) (hne : p≠q)
    (hs : (p.2=0 ∧ q.2=0) ∨ (leftSlack p=0 ∧ leftSlack q=0) ∨
      (rightSlack a p=0 ∧ rightSlack a q=0))
    (h : signedLine p q (a/2,height a/3)≤0) :
    CWStep a p q := by
  have hk : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hh := height_pos ha
  rcases hs with hs|hs|hs
  · left
    have hx : p.1≠q.1 := fun he => hne (Prod.ext he (hs.1.trans hs.2.symm))
    have he : signedLine p q (a/2,height a/3)=(q.1-p.1)*(height a/3) := by
      unfold signedLine det
      dsimp only
      rw [hs.1,hs.2]
      ring
    rw [he] at h
    refine ⟨hs.1,hs.2,?_⟩
    by_contra! hn
    have hp : 0<q.1-p.1 := sub_pos.mpr (lt_of_le_of_ne hn hx)
    exact (not_lt_of_ge h) (mul_pos hp (by positivity))
  · right; left
    have hp : p.2=Real.sqrt 3*p.1 := by unfold leftSlack at hs; linarith [hs.1]
    have hq : q.2=Real.sqrt 3*q.1 := by unfold leftSlack at hs; linarith [hs.2]
    have hx : p.1≠q.1 := fun he => hne (Prod.ext he (by rw [hp,hq,he]))
    have he : signedLine p q (a/2,height a/3)=-(q.1-p.1)*(height a*2/3) := by
      unfold signedLine det
      dsimp only
      rw [hp,hq]
      unfold height
      ring
    rw [he] at h
    refine ⟨hs.1,hs.2,?_⟩
    by_contra! hn
    have hp' : 0< -(q.1-p.1) := by
      have : q.1<p.1 := lt_of_le_of_ne hn hx.symm
      linarith
    exact (not_lt_of_ge h) (mul_pos hp' (by positivity))
  · right; right
    have hp : p.2=Real.sqrt 3*(a-p.1) := by unfold rightSlack at hs; linarith [hs.1]
    have hq : q.2=Real.sqrt 3*(a-q.1) := by unfold rightSlack at hs; linarith [hs.2]
    have hx : p.1≠q.1 := fun he => hne (Prod.ext he (by rw [hp,hq,he]))
    have he : signedLine p q (a/2,height a/3)=-(q.1-p.1)*(height a*2/3) := by
      unfold signedLine det
      dsimp only
      rw [hp,hq]
      unfold height
      ring
    rw [he] at h
    refine ⟨hs.1,hs.2,?_⟩
    by_contra! hn
    have hp' : 0< -(q.1-p.1) := by
      have : q.1<p.1 := lt_of_le_of_ne hn hx.symm
      linarith
    exact (not_lt_of_ge h) (mul_pos hp' (by positivity))

theorem centroid_mem (a : ℝ) : (a/2,height a/3)∈triangle a := by
  apply bary_mem
  refine ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;> dsimp <;> ring

open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
variable {A : Type*} [Fintype A] {n : Option A → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : Option A → Set Plane}

/-- The triangle side direction is derived from the original exterior
germ exactly as for the already checked square. -/
theorem raw_triangle_clockwise
    (D : Data n v s Q) (V : Finset Plane) (a : ℝ) (ha : 0<a)
    (hb : ∀ i, frontier (Q i)= ⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier (triangle a))
    (hdis : Disjoint (triangle a) (interior (Q none)))
    (d : Occurrence n s) (ho : d.1=none) :
    CWStep a (D.start d) (D.finish d) := by
  have hf := cell_boundary V hb hex d
  rw [ho,hfront] at hf
  have hm := hf (directed_midpoint_mem D d)
  have hst := hf (endpoint_membership D V hex d).1.1
  have hfn := hf (endpoint_membership D V hex d).2.1
  rw [(triangle_closed a ha).frontier_eq] at hst hfn
  have hmem := hm
  rw [(triangle_closed a ha).frontier_eq] at hmem
  have hg := D.left_germ d.1 d.2
  change SideAt (Q d.1) (D.start d) (D.finish d)
    (edgePoint (D.start d) (D.finish d) (1/2)) true at hg
  rw [ho] at hg
  have hr := convex_target_right (triangle a) (Q none) (D.start d) (D.finish d)
    (a/2,height a/3) (convex_convexHull ℝ _) hdis hmem.1 (centroid_mem a) hg
  exact clockwise a ha _ _ (D.nondegenerate d.1 d.2)
    (midpoint_side a ha _ _ hst.1 hfn.1 hm) hr

end
end PolygonDissection.TargetTriangleSides
