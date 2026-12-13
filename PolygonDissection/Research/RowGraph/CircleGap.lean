import PolygonDissection.Research.RowGraph.Acute

/-! # The long chord test inside a regular hexagon

For two points p,q on the unit circle separated by √3, the defect
of the 60 degree cone factors into the power of the observation
point and a second expression with a controlled sign.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

theorem gram (x y z : Plane) :
    dot x x * dot y y * dot z z + 2 * dot x y * dot x z * dot y z -
      dot x x * dot y z ^ 2 - dot y y * dot x z ^ 2 - dot z z * dot x y ^ 2 = 0 := by
  unfold dot
  ring

theorem distance_dot (x y : Plane) :
    sqDist x y = dot x x + dot y y - 2 * dot x y := by
  unfold sqDist dot
  ring

theorem observe (x y z : Plane) :
    dot (diff x z) (diff y z) = dot x y - dot x z - dot y z + dot z z := by
  unfold dot diff
  ring

theorem circle_factor (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 3) (z : Plane) :
    slack z x y =
      -3 * (1-dot z z) * (1-dot z z + 2*dot (diff x z) (diff y z)) := by
  rw [distance_dot,u,v] at len
  have h : dot x y = -1/2 := by linarith
  have e := gram x y z
  rw [u,v,h] at e
  rw [slack,observe,distance_dot,distance_dot,u,v,h]
  linear_combination -4 * e

theorem long_chord (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 3)
    (disk : dot z z ≤ 1) (cone : 0 ≤ slack z x y)
    (acute : 0 ≤ dot (diff x z) (diff y z)) :
    dot z z = 1 ∧ slack z x y = 0 := by
  have e := circle_factor u v len z
  rcases disk.eq_or_lt with eq|lt
  · exact ⟨eq,by rw [e,eq]; ring⟩
  have h : 0 < 1 - dot z z := by linarith
  have k := add_pos_of_pos_of_nonneg h (show 0 ≤ 2 * dot (diff x z) (diff y z) by positivity)
  exact (not_lt.mpr cone (e.trans_lt (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) h) k))).elim

theorem opposite_ends (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 4)
    (disk : dot z z ≤ 1) : dot (diff x z) (diff y z) ≤ 0 := by
  rw [distance_dot,u,v] at len
  have h : dot x y = -1 := by linarith
  have e := gram x y z
  rw [u,v,h] at e
  rw [observe,h]
  have sum : dot x z + dot y z = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination -e
  linarith

theorem disk {x : Plane} (h : x ∈ hexagon) : dot x x ≤ 1 := by
  have le := radial_distance (a := 1) (c := 0) (n := 6) h
  rw [sub_zero,norm_one] at le
  have t := pow_le_pow_left₀ (norm_nonneg _) le 2
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at t
  exact t

/-- The indexed vertices of the unit hexagon. -/
def V := vertex 0 1 6

theorem unit (i : Fin 6) : dot (V i) (V i) = 1 := by
  have n : ‖Aligned.coord (V i)‖ = 1 := by
    rw [V,vertex,coord_pt,zero_add,radial_norm,norm_one]
  have h := congrArg (· ^ 2) n
  dsimp only at h
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at h
  exact h

theorem on_circle (h : z ∈ hexagon) (e : dot z z = 1) : ∃ i, V i = z := by
  apply on_unit_circle (n := 6) one_ne_zero 0 h
  rw [frame,sub_zero,norm_div,radial_norm,norm_one,div_one]
  have t : ‖Aligned.coord z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    exact e
  nlinarith [norm_nonneg (Aligned.coord z)]

theorem at_vertex (i : Fin 6) : trueCorner hexagon (V i) :=
  RegularHull.corner 0 one_ne_zero (by decide) i

theorem v_inj : Function.Injective V := vertex_injective one_ne_zero _ _

theorem next_six (i : Fin 6) : ProblemStatement.next i = i+1 := by
  exact (by decide : ∀ j : Fin 6, ProblemStatement.next j = j+1) i

theorem full_six (i : Fin 6) : trueEdge hexagon (V i) (V (i+1)) := by
  rw [← next_six]
  exact side_true _ one_ne_zero (by decide) i

theorem radial_add1 (i : Fin 6) : radial 1 (i+1) = radial 1 i * Aligned.step 6 := by
  rw [← next_six,radial_next]

theorem chord_square (i : Fin 6) (t : ℕ) :
    sqDist (V (i+t)) (V i) = 2 * (1 - (Aligned.step 6 ^ t).re) := by
  have e : radial 1 (i+(t : Fin 6)) = radial 1 i * Aligned.step 6 ^ t := by
    induction t with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← add_assoc,radial_add1,ih,pow_succ,mul_assoc]
  rw [sq_norm]
  unfold V
  rw [vertex,vertex,coord_pt,coord_pt,add_sub_add_left_eq_sub,e,
    show radial 1 i * Aligned.step 6 ^ t - radial 1 i =
      radial 1 i * (Aligned.step 6 ^ t - 1) by ring,norm_mul,radial_norm,norm_one,one_mul,
    unit_distance (Conjugates.unit_power 6 t)]

theorem short (i : Fin 6) : sqDist (V (i+1)) (V i) = 1 := by
  have h := chord_square i 1
  norm_num [step_six] at h
  exact h

theorem long (i : Fin 6) : sqDist (V (i+2)) (V i) = 3 := by
  have h := chord_square i 2
  rw [step_six] at h
  norm_num [sq] at h
  nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3)]

theorem diam (i : Fin 6) : sqDist (V (i+3)) (V i) = 4 := by
  have h := chord_square i 3
  have e : Aligned.step 6 ^ 3 = -1 := by
    rw [Conjugates.step_pow]
    norm_num
  rw [e] at h
  norm_num at h
  exact h

theorem dot_comm (p q : Plane) : dot p q = dot q p := by unfold dot; ring

theorem dist_comm (p q : Plane) : sqDist p q = sqDist q p := by unfold sqDist; ring

theorem plus_one (i : Fin 6) : dot (V i) (V (i+1)) = 1/2 := by
  have g := short i
  rw [distance_dot,unit,unit,dot_comm] at g
  linarith

theorem plus_two (i : Fin 6) : dot (V i) (V (i+2)) = -(1/2) := by
  have g := long i
  rw [distance_dot,unit,unit,dot_comm] at g
  linarith

theorem minus (i : Fin 6) : V (i+3) = -V i := by
  apply ProblemNormalization.eq_of_sqDist_eq_zero
  have d := diam i
  rw [distance_dot,unit,unit] at d
  have h : sqDist (V (i+3)) (-V i) =
      dot (V (i+3)) (V (i+3)) + dot (V i) (V i) + 2 * dot (V (i+3)) (V i) := by
    simp [dot,sqDist];ring
  rw [h,unit,unit]
  linarith

theorem frame_projection (i : Fin 6) (p : Plane) : dot (V i) p = (frame 0 1 i p).re := by
  rw [V,vertex,zero_add,frame,sub_zero,div_eq_mul_inv,
    Complex.inv_eq_conj (by rw [radial_norm,norm_one] : ‖radial 1 i‖ = 1)]
  simp [Complex.mul_re,Aligned.coord,dot,pt]
  ring

variable {i j : Fin 6}

theorem dot_other (ne : i ≠ j) : dot (V i) (V j) ≤ 1/2 := by
  rw [frame_projection]
  simpa [V,step_six] using projected_vertex one_ne_zero 0 ne

theorem adjacent_sum (ne : i ≠ j) (m : z ∈ hexagon) :
    dot (V i) z + dot (V j) z ≤ 3/2 := by
  rw [frame_projection,frame_projection]
  have e := pair_support (c := 0) one_ne_zero ne m
  rw [step_six] at e
  norm_num at e
  linarith

end
end PolygonDissection.Research.RowGraph.Hex
