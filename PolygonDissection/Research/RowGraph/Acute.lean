import PolygonDissection.Research.RowGraph.FullSide
import PolygonDissection.TargetAcuteCone

/-! # The equality case of the 60-degree cone

Two vectors in the corner cone of the standard triangle have
nonnegative dot product, and 4 times its square is at least the
product of the squared lengths. Equality at two nonzero vectors
forces them onto the walls of the cone.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

theorem triangle_corners (pos : 0 < a) (p : Plane) :
    trueCorner (triangle a) p ↔ ∃ i : Fin 3, T a i = p := by
  let b := radius 3 a
  have nz : b ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (forward_step (by decide))
  have eq (i : Fin 3) : T a i = vertex (-b) b 3 i := by
    rw [show vertex (-b) b 3 i = _ from on_standard (by decide) a i]
    fin_cases i <;> ext <;> norm_num [TargetCornerOwnership.corner,pt,Finset.sum_range_succ,
      step_three] <;> ring
  rw [← standard_three]
  constructor
  · intro h
    obtain ⟨i,t⟩ := listed (-b) nz (by decide : 3 ≤ 3) h
    exact ⟨i,(eq i).trans t⟩
  rintro ⟨i,rfl⟩
  rw [eq]
  exact RegularHull.corner _ nz (by decide) i

theorem distinct (pos : 0 < a) : Function.Injective (T a) := by
  intro i j e
  by_contra ne
  have h := TargetCornerOwnership.corner_dist a i j ne
  rw [e] at h
  simp [sqDist] at h
  exact (sq_pos_of_pos pos).ne h

theorem between_corners (pos : 0 < a) {i j : Fin 3} (ne : i ≠ j) :
    trueEdge (triangle a) (T a i) (T a j) := by
  obtain ⟨s,c,h⟩ := triangle_regular pos
  exact triangle_side s c h ((triangle_corners pos _).mpr ⟨i,rfl⟩)
    ((triangle_corners pos _).mpr ⟨j,rfl⟩) ((distinct pos).ne ne)

theorem dot_combo (e f : Plane) (r s t u k : ℝ)
    (he : dot e e = k) (hf : dot f f = k) (hef : 2 * dot e f = k) :
    2 * dot (combo e f r s) (combo e f t u) = (2*r*t + 2*s*u + r*u + s*t)*k := by
  simp only [dot,combo] at *
  linear_combination 2*r*t*he + 2*s*u*hf + (r*u+s*t)*hef

theorem combo_sq (e f : Plane) (r s k : ℝ)
    (he : dot e e = k) (hf : dot f f = k) (hef : 2 * dot e f = k) :
    dot (combo e f r s) (combo e f r s) = (r^2 + s^2 + r*s)*k := by
  linear_combination dot_combo e f r s r s k he hf hef / 2

/-- Algebraic measure of the 60-degree bound. -/
def slack (z x y : Plane) := 4*dot (diff x z) (diff y z)^2 - sqDist x z * sqDist y z

theorem sq_dot (x z : Plane) : sqDist x z = dot (diff x z) (diff x z) := by
  simp [dot,sqDist,diff,pow_two]

theorem exact_slack (a : ℝ) (i : Fin 3) {p q : Plane} {r s t u : ℝ}
    (x : diff p (T a i) = combo (diff (T a (i+1)) (T a i)) (diff (T a (i+2)) (T a i)) r s)
    (y : diff q (T a i) = combo (diff (T a (i+1)) (T a i)) (diff (T a (i+2)) (T a i)) t u) :
    slack (T a i) p q = 3*(r*t+s*u+r*u)*(r*t+s*u+s*t)*a^4 := by
  obtain ⟨h,g,b⟩ := corner_directions a i
  rw [slack,sq_dot,sq_dot,x,y,show (4:ℝ) = 2^2 by norm_num,← mul_pow,
    dot_combo _ _ _ _ _ _ _ h g b,combo_sq _ _ _ _ _ h g b,combo_sq _ _ _ _ _ h g b]
  ring

theorem contains_bound (a : ℝ) (i : Fin 3) (hx : x ∈ triangle a) (hy : y ∈ triangle a) :
    0 ≤ slack (T a i) x y := by
  obtain ⟨_,_,p,q,_,e⟩ := corner_cone a i hx
  obtain ⟨_,_,g,h,_,f⟩ := corner_cone a i hy
  rw [exact_slack _ _ e f]
  positivity

theorem combo_left {z p q v : Plane} {t : ℝ} (h : 0 ≤ t) (k : t ≤ 1)
    (e : diff z p = combo (diff q p) v t 0) : z ∈ segment ℝ p q := by
  refine ⟨1-t,t,by linarith,h,by ring,?_⟩
  simp only [diff,combo,zero_mul,add_zero,Prod.mk.injEq] at e
  ext <;> simp <;> linarith

theorem on_wall (pos : 0 < a) (i : Fin 3) (hx : x ∈ triangle a) (hy : y ∈ triangle a)
    (ny : y ≠ T a i) (zero : slack (T a i) x y = 0) :
    ∃ j : Fin 3, j ≠ i ∧ x ∈ segment ℝ (T a i) (T a j) := by
  obtain ⟨r,s,p,q,le,e⟩ := corner_cone a i hx
  obtain ⟨t,u,g,h,_,f⟩ := corner_cone a i hy
  rw [exact_slack a i e f] at zero
  rcases p.eq_or_lt with p|p
  · subst r
    refine ⟨i+2,by fin_cases i <;> decide,
      combo_left (v := diff (T a (i+1)) (T a i)) q (by linarith) ?_⟩
    rw [e]
    simp [combo]
  rcases q.eq_or_lt with q|q
  · subst s
    exact ⟨i+1,by fin_cases i <;> decide,combo_left p.le (by linarith) e⟩
  have nonzero : 0 < r*t+s*u := by
    rcases g.eq_or_lt with g|g
    · subst t
      have hu : 0 < u := by
        rcases h.eq_or_lt with b|b
        · subst u
          exact (diff_ne_zero ny (by rw [f]; simp [combo])).elim
        exact b
      positivity
    positivity
  have n : 0 < 3*(r*t+s*u+r*u)*(r*t+s*u+s*t)*a^4 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg nonzero (by positivity)))
      (add_pos_of_pos_of_nonneg nonzero (by positivity))) (by positivity)
  exact (n.ne' zero).elim

theorem rigid_slack (f : RigidMotion) (z x y) :
    slack (f.toEquiv z) (f.toEquiv x) (f.toEquiv y) = slack z x y := by
  rw [slack,rigid_dot,f.preserves,f.preserves,slack]

theorem slack_symm (z x y) : slack z x y = slack z y x := by
  unfold slack dot
  ring

end
end PolygonDissection.Research.RowGraph.Hex
