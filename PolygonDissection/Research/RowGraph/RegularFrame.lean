import PolygonDissection.Research.RowGraph.SignTransfer

/-! # Regular polygons specified by their centre and one vertex

The radius vector is any nonzero complex number. Complex multiplication
is only a notation for a pair of real coordinates and a similarity.
The host is an ordinary convex hull in PD's plane.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

/-- The conversion back to PD's coordinate plane. -/
def pt (z : ℂ) : Plane := (z.re,z.im)

@[simp] theorem coord_pt (z : ℂ) : coord (pt z) = z := rfl
@[simp] theorem pt_coord (p : Plane) : pt (coord p) = p := rfl

def radial (a : ℂ) (i : Fin n) := a * step n ^ i.val
def vertex (c a : ℂ) (n : ℕ) (i : Fin n) := pt (c + radial a i)
def polygon (c a : ℂ) (n : ℕ) := convexHull ℝ (Set.range (vertex c a n))
def frame (c a : ℂ) (i : Fin n) (p : Plane) := (coord p - c) / radial a i
def sideLength (a : ℂ) (n : ℕ) := ‖a‖ * ‖step n - 1‖

theorem radial_norm (a : ℂ) (i : Fin n) : ‖radial a i‖ = ‖a‖ := by
  rw [radial,norm_mul,unit_power,mul_one]

theorem radial_ne (ha : a ≠ 0) (i : Fin n) : radial a i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [radial_norm]; exact norm_ne_zero_iff.mpr ha)

theorem radial_next (a : ℂ) (i : Fin n) :
    radial a (ProblemStatement.next i) = radial a i * step n := by
  rw [radial,ProblemStatement.next,← step_mod (Nat.zero_lt_of_lt i.isLt),pow_succ,radial,mul_assoc]


theorem vertex_injective (ha : a ≠ 0) (c : ℂ) (n : ℕ) :
    Function.Injective (vertex c a n) := by
  intro i j h
  have hv := congrArg coord h
  simp only [vertex,coord_pt,radial,add_right_inj,mul_right_inj' ha] at hv
  exact Fin.ext ((step_primitive (Nat.zero_lt_of_lt i.isLt)).pow_inj i.isLt j.isLt hv)

theorem next_next (h : 3 ≤ n) (i : Fin n) :
    ProblemStatement.next (ProblemStatement.next i) ≠ i := by
  intro e
  have a := radial_next (1:ℂ) (ProblemStatement.next i)
  rw [e,radial_next,mul_assoc,← sq] at a
  have b := mul_left_cancel₀ (radial_ne (a:=1) one_ne_zero i) ((mul_one _).trans a)
  exact (not_le_of_gt (show 2 < n by omega))
    (Nat.le_of_dvd (by decide : 0 < 2)
      (((step_primitive (by omega : 0 < n)).pow_eq_one_iff_dvd _).mp b.symm))

theorem side_pos (ha : a ≠ 0) (h : 3 ≤ n) : 0 < sideLength a n :=
  mul_pos (norm_pos_iff.mpr ha)
    (norm_pos_iff.mpr (sub_ne_zero.mpr ((step_primitive (by omega : 0 < n)).ne_one (by omega))))

theorem frame_coord (ha : a ≠ 0) (c : ℂ) (i : Fin n) (p : Plane) :
    coord p = c + radial a i * frame c a i p := by
  rw [frame,mul_div_cancel₀ _ (radial_ne ha _)]
  abel

theorem frame_vertex (ha : a ≠ 0) (c : ℂ) (i : Fin n) :
    frame c a i (vertex c a n i) = 1 := by
  rw [frame,vertex,coord_pt,add_sub_cancel_left,div_self (radial_ne ha _)]

theorem frame_next_vertex (ha : a ≠ 0) (c : ℂ) (i : Fin n) :
    frame c a i (vertex c a n (ProblemStatement.next i)) = step n := by
  rw [frame,vertex,coord_pt,add_sub_cancel_left,radial_next,mul_div_cancel_left₀ _ (radial_ne ha _)]

theorem frame_next (c a : ℂ) (i : Fin n) (p : Plane) :
    frame c a (ProblemStatement.next i) p = conj (step n) * frame c a i p := by
  rw [frame,radial_next,frame,div_mul_eq_div_div,div_eq_mul_inv _ (step n),
    Complex.inv_eq_conj (z := step n) (rot_norm _),mul_comm]

theorem frame_unit (ha : a ≠ 0) (c : ℂ) (i j : Fin n) :
    ‖frame c a i (vertex c a n j)‖ = 1 := by
  rw [frame,vertex,coord_pt,add_sub_cancel_left,norm_div,radial_norm,radial_norm,
    div_self (norm_ne_zero_iff.mpr ha)]

theorem frame_root (ha : a ≠ 0) (c : ℂ) (i j : Fin n) :
    ∃ k < n, frame c a i (vertex c a n j) = step n ^ k := by
  have hn := Nat.zero_lt_of_lt i.isLt
  refine ⟨(n+j.val-i.val)%n,Nat.mod_lt _ hn,?_⟩
  rw [← step_mod hn,frame,vertex,coord_pt,add_sub_cancel_left,
    div_eq_iff (radial_ne ha _),radial,radial,mul_left_comm,← pow_add,
    Nat.sub_add_cancel (by omega),pow_add,(step_primitive hn).pow_eq_one,one_mul]

theorem coord_smul (r : ℝ) (p : Plane) : coord (r • p) = (r:ℂ) * coord p := by
  apply Complex.ext <;> simp [coord,Complex.mul_re,Complex.mul_im]

theorem coord_add (p q : Plane) : coord (p + q) = coord p + coord q := rfl

theorem coord_sum {ι : Type*} (S : Finset ι) (p : ι → Plane) :
    coord (∑ i ∈ S, p i) = ∑ i ∈ S, coord (p i) := by
  let F : Plane →+ ℂ := ⟨⟨coord,rfl⟩,coord_add⟩
  exact map_sum F _ _

theorem frame_affine (c a : ℂ) (i : Fin n) (p q : Plane)
    {r s : ℝ} (sum : r + s = 1) :
    frame c a i (r • p + s • q) = r • frame c a i p + s • frame c a i q := by
  rw [frame,coord_add,coord_smul,coord_smul,frame,frame,Complex.real_smul,Complex.real_smul]
  rw [show s = 1-r by linarith]
  push_cast
  ring

theorem continuous_coord : Continuous coord := by
  have eq : coord = fun p => (p.1:ℂ) + (p.2:ℂ) * Complex.I :=
    funext fun p => (Complex.re_add_im (coord p)).symm
  rw [eq]
  fun_prop

theorem continuous_frame (c a : ℂ) (i : Fin n) : Continuous (frame c a i) :=
  (continuous_coord.sub continuous_const).div_const _

end
end PolygonDissection.Research.RowGraph.RegularHull
