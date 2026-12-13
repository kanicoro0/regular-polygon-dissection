import PolygonDissection.Research.RowGraph.ApexEdges

/-! # Coordinates of the first two vertices of a displaced hexagonal side pair

In a triangular frame the second point after the apex is independent
of which arm has unit length. We keep the two actual arm directions.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

open ProblemNormalization TargetCornerOwnership
variable {t u v : Fin 3}

def arm (a : ℝ) (x y : Plane) := mix x y a⁻¹

def bend (a : ℝ) (x y z : Plane) :=
  x + a⁻¹ • (y-x) + a⁻¹ • (z-x)

theorem bend_swap (a : ℝ) (x y z : Plane) : bend a x y z = bend a x z y :=
  add_right_comm ..

theorem arm_unique (pos : 0 < a) (m : z ∈ segment ℝ x y)
    (d : sqDist x y = a^2) (h : sqDist z x = 1) : z = arm a x y := by
  obtain ⟨s,r,_,pr,e,rfl⟩ := m
  rw [show s = 1-r by linarith,← mix_eq_smul] at h ⊢
  rw [sqDist_mix_left,d,← mul_pow] at h
  have hr : r*a = 1 := by nlinarith [mul_nonneg pr pos.le]
  rw [show r = a⁻¹ from eq_inv_of_mul_eq_one_left hr]
  rfl

theorem triangle_frame (a : ℝ) (t u v : Fin 3) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (hz : z ∈ triangle a) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ diff z (T a t) =
      combo (diff (T a u) (T a t)) (diff (T a v) (T a t)) r s := by
  obtain ⟨r,s,p,q,_,e⟩ := corner_cone a t hz
  have pair : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (j = i+1 ∧ k = i+2) ∨ (j = i+2 ∧ k = i+1) := by decide
  rcases pair t u v tu tv uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨r,s,p,q,e⟩
  exact ⟨s,r,q,p,by rw [e];simp [combo,add_comm]⟩

theorem triangular_gram {x y z : Plane} (u : sqDist y x = a^2) (v : sqDist z x = a^2)
    (w : sqDist y z = a^2) :
    dot (diff y x) (diff y x) = a^2 ∧ dot (diff z x) (diff z x) = a^2 ∧
      2 * dot (diff y x) (diff z x) = a^2 := by
  rw [← sq_dot,← sq_dot,dot_polarization,u,v,w]
  simp

theorem coordinates {r s : ℝ} (p : 0 < a) (ps : 0 ≤ s)
    (norm : (r^2+s^2+r*s)*a^2 = 3)
    (d : (2*a⁻¹*r + a⁻¹*s)*a^2 = 3) :
    r = a⁻¹ ∧ s = a⁻¹ := by
  have t : 2*(r*a) + s*a = 3 := by
    rw [← d]; field_simp;ring
  have u : (s*a)^2 = 1 := by
    linear_combination 4/3*norm - (2*(r*a)+s*a+3)/3*t
  have ss : s*a = 1 := by nlinarith [mul_nonneg ps p.le]
  exact ⟨eq_inv_of_mul_eq_one_left (by linarith),eq_inv_of_mul_eq_one_left ss⟩

theorem bend_unique {p q : Plane} (pos : 0 < a) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (m : p ∈ segment ℝ (T a t) (T a u)) (inT : q ∈ triangle a)
    (ab : sqDist p (T a t) = 1) (bc : sqDist q p = 1) (ac : sqDist q (T a t) = 3) :
    p = arm a (T a t) (T a u) ∧ q = bend a (T a t) (T a u) (T a v) := by
  have b := arm_unique pos m (corner_dist _ _ _ tu) ab
  refine ⟨b,?_⟩
  obtain ⟨r,s,_,ps,h⟩ := triangle_frame a t u v tu tv uv inT
  obtain ⟨i,j,k⟩ := triangular_gram (corner_dist a _ _ tu.symm)
    (corner_dist a _ _ tv.symm) (corner_dist a _ _ uv)
  have g : diff p (T a t) =
      combo (diff (T a u) (T a t)) (diff (T a v) (T a t)) a⁻¹ 0 := by
    rw [b]
    ext <;> simp [arm,mix,diff,combo] <;> ring
  have d := dot_polarization p q (T a t)
  rw [g,h,dot_combo _ _ _ _ _ _ _ i j k,ab,ac,
    show sqDist p q = sqDist q p by unfold sqDist; ring,bc] at d
  rw [sq_dot,h,combo_sq _ _ _ _ _ i j k] at ac
  obtain ⟨rfl,rfl⟩ := coordinates pos ps ac (by linarith)
  simp only [combo,diff,Prod.mk.injEq] at h
  ext <;> simp [bend] <;> linarith

end
end PolygonDissection.Research.RowGraph.Hex
