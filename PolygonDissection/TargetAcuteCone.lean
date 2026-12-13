import PolygonDissection.TargetCornerGeometry

/-! Metric part of the square diagonal obstruction. Uses the actual
triangle's barycentric data and rigid squared-distance preservation.
The endpoint case also needs the unique-owner short rays.
Draft pending target build and audit. -/
namespace PolygonDissection.TargetAcuteCone
open Set
open ProblemStatement TargetCornerOwnership TargetCornerGeometry
noncomputable section

def dot (p q : Plane) : ℝ := p.1*q.1+p.2*q.2

def diff (p q : Plane) : Plane := (p.1-q.1,p.2-q.2)

def combo (u v : Plane) (r s : ℝ) : Plane :=
  (r*u.1+s*v.1,r*u.2+s*v.2)

theorem dot_polarization (p q z : Plane) :
    2*dot (diff p z) (diff q z) =
      sqDist p z+sqDist q z-sqDist p q := by
  dsimp [dot,diff,sqDist]
  ring

theorem rigid_dot (f : RigidMotion) (p q z : Plane) :
    dot (diff (f.toEquiv p) (f.toEquiv z)) (diff (f.toEquiv q) (f.toEquiv z)) =
      dot (diff p z) (diff q z) := by
  have h := dot_polarization (f.toEquiv p) (f.toEquiv q) (f.toEquiv z)
  rw [f.preserves,f.preserves,f.preserves] at h
  linarith [dot_polarization p q z]

theorem corner_cone (a : ℝ) (i : Fin 3) {p : Plane}
    (hp : p ∈ triangle a) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s ≤ 1 ∧
      diff p (corner a i) =
        combo (diff (corner a (i+1)) (corner a i))
          (diff (corner a (i+2)) (corner a i)) r s := by
  obtain ⟨r,s,t,hr,hs,ht,hall,hx,hy⟩ := triangle_bary a hp
  fin_cases i
  · refine ⟨s,t,hs,ht,by linarith,?_⟩
    apply Prod.ext
    · change p.1-0 = s*(a-0)+t*(a/2-0)
      rw [hx]
      ring
    · change p.2-0 = s*(0-0)+t*(Real.sqrt 3*a/2-0)
      rw [hy]
      simp [height]
  · refine ⟨t,r,ht,hr,by linarith,?_⟩
    apply Prod.ext
    · change p.1-a = t*(a/2-a)+r*(0-a)
      rw [hx]
      nlinarith [congrArg (fun x : ℝ => x*a) hall]
    · change p.2-0 = t*(Real.sqrt 3*a/2-0)+r*(0-0)
      rw [hy]
      simp [height]
  · refine ⟨r,s,hr,hs,by linarith,?_⟩
    apply Prod.ext
    · change p.1-a/2 = r*(0-a/2)+s*(a-a/2)
      rw [hx]
      nlinarith [congrArg (fun x : ℝ => x*a) hall]
    · change p.2-Real.sqrt 3*a/2 =
        r*(0-Real.sqrt 3*a/2)+s*(0-Real.sqrt 3*a/2)
      rw [hy]
      unfold height
      nlinarith [congrArg (fun x : ℝ => x*(Real.sqrt 3*a/2)) hall]

theorem corner_directions (a : ℝ) (i : Fin 3) :
    let e := diff (corner a (i+1)) (corner a i)
    let f := diff (corner a (i+2)) (corner a i)
    dot e e = a^2 ∧ dot f f = a^2 ∧ 2*dot e f = a^2 := by
  have h₁ : i+1 ≠ i := by fin_cases i <;> decide
  have h₂ : i+2 ≠ i := by fin_cases i <;> decide
  have h₃ : i+1 ≠ i+2 := by fin_cases i <;> decide
  have hd₁ := corner_dist a (i+1) i h₁
  have hd₂ := corner_dist a (i+2) i h₂
  have hd₃ := corner_dist a (i+1) (i+2) h₃
  dsimp
  refine ⟨?_,?_,?_⟩
  · simpa only [dot,diff,sqDist,pow_two] using hd₁
  · simpa only [dot,diff,sqDist,pow_two] using hd₂
  · rw [dot_polarization,hd₁,hd₂,hd₃]
    ring

/-- Two nonzero vectors in the actual corner cone have positive dot
product. This replaces a numeric angle computation by exact algebra. -/
theorem cone_positive (e f : Plane) (k r s u v : ℝ)
    (hk : 0 < k)
    (he : dot e e=k) (hf : dot f f=k) (hef : 2*dot e f=k)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : combo e f r s ≠ (0,0)) (h₂ : combo e f u v ≠ (0,0)) :
    0 < dot (combo e f r s) (combo e f u v) := by
  have hrs : 0 < r+s := by
    by_contra! hn
    have hr0 : r=0 := by linarith
    have hs0 : s=0 := by linarith
    exact h₁ (by simp [combo,hr0,hs0])
  have huv : 0 < u+v := by
    by_contra! hn
    have hu0 : u=0 := by linarith
    have hv0 : v=0 := by linarith
    exact h₂ (by simp [combo,hu0,hv0])
  have heq : 2*dot (combo e f r s) (combo e f u v) =
      2*(r*u)*dot e e+2*(s*v)*dot f f+(r*v+s*u)*(2*dot e f) := by
    dsimp [dot,combo]
    ring
  rw [he,hf,hef] at heq
  have hsum : 2*(r*u)*k+2*(s*v)*k+(r*v+s*u)*k =
      k*((r+s)*(u+v))+k*(r*u)+k*(s*v) := by ring
  rw [hsum] at heq
  have hpos := mul_pos hk (mul_pos hrs huv)
  have hn₁ := mul_nonneg hk.le (mul_nonneg hr hu)
  have hn₂ := mul_nonneg hk.le (mul_nonneg hs hv)
  linarith

theorem diff_ne_zero {p q : Plane} (h : p≠q) : diff p q ≠ (0,0) := by
  intro he
  apply h
  apply Prod.ext
  · have hh := congrArg Prod.fst he
    dsimp [diff] at hh
    linarith
  · have hh := congrArg Prod.snd he
    dsimp [diff] at hh
    linarith

theorem triangle_corner_acute (a : ℝ) (ha : 0 < a) (i : Fin 3)
    (p q : Plane) (hp : p ∈ triangle a) (hq : q ∈ triangle a)
    (hpne : p≠corner a i) (hqne : q≠corner a i) :
    0 < dot (diff p (corner a i)) (diff q (corner a i)) := by
  obtain ⟨r,s,hr,hs,_,hpr⟩ := corner_cone a i hp
  obtain ⟨u,v,hu,hv,_,hqr⟩ := corner_cone a i hq
  have hd := corner_directions a i
  dsimp at hd
  have h₁ := diff_ne_zero hpne
  have h₂ := diff_ne_zero hqne
  rw [hpr] at h₁
  rw [hqr] at h₂
  rw [hpr,hqr]
  exact cone_positive _ _ (a^2) r s u v (by positivity) hd.1 hd.2.1 hd.2.2
    hr hs hu hv h₁ h₂

/-- The two opposite square vertices subtend a nonacute angle at every
point of the square. -/
theorem diagonal_dot_nonpos (z : Plane) (hz : z ∈ square 1) :
    dot (diff (0,0) z) (diff (1,1) z) ≤ 0 := by
  change 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 at hz
  dsimp [dot,diff]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.1 (sub_nonpos.mpr hz.2.1),
    mul_nonpos_of_nonneg_of_nonpos hz.2.2.1 (sub_nonpos.mpr hz.2.2.2)]

/-- If the rigid image of a piece containing a triangle corner also
contains both square diagonal endpoints, that corner's image is one
of the endpoints. The exceptional endpoint case is a separate lemma. -/
theorem diagonal_forces_corner_endpoint (a : ℝ) (ha : 0<a)
    (P : Set Plane) (hP : P ⊆ triangle a) (i : Fin 3)
    (hc : corner a i ∈ P) (f : RigidMotion)
    (hfit : f.toEquiv '' P ⊆ square 1)
    (hp : (0,0) ∈ f.toEquiv '' P) (hq : (1,1) ∈ f.toEquiv '' P) :
    f.toEquiv (corner a i) = (0,0) ∨ f.toEquiv (corner a i) = (1,1) := by
  by_contra hn
  obtain ⟨p,hpP,hp⟩ := hp
  obtain ⟨q,hqP,hq⟩ := hq
  have hpne : p≠corner a i := fun h => hn (Or.inl (h ▸ hp))
  have hqne : q≠corner a i := fun h => hn (Or.inr (h ▸ hq))
  have hpos := triangle_corner_acute a ha i p q (hP hpP) (hP hqP) hpne hqne
  have h := rigid_dot f p q (corner a i)
  rw [hp,hq] at h
  have hneg := diagonal_dot_nonpos _ (hfit ⟨_,hc,rfl⟩)
  linarith

end
end PolygonDissection.TargetAcuteCone
