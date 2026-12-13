import PolygonDissection.Research.RowGraph.Conjugates
import PolygonDissection.Research.RowGraph.Conductor

/-! # Separating the side ratio by signs of conjugates

Keep a real number when its image by the second embedding is still
real. The cotangents transform with one common sign, coming from i.
After a square the side ratio cannot account for opposite signs.
-/
namespace PolygonDissection.Research.RowGraph
open Aligned
open scoped ComplexConjugate Real Classical
noncomputable section
namespace Conjugates
open UnitSigns

variable {m n s : ℕ}

theorem unit_power (m s : ℕ) : ‖step m ^ s‖ = 1 := by
  rw [norm_pow,step,rot_norm,one_pow]

theorem slope_sign (hm : 3 ≤ m) (co : s.Coprime m) :
    (Upper m s ∧ 0 < slope (step m ^ s)) ∨
    (¬ Upper m s ∧ slope (step m ^ s) < 0) := by
  obtain ⟨h1,h2⟩ := reduced_not_zero hm co
  have hm' : 0 < (m:ℝ) := by positivity
  have ht : (s%m:ℕ) < m := Nat.mod_lt _ (by omega)
  have unit := unit_power m s
  rw [step_mod (by omega),step_pow] at unit ⊢
  let z := rot (2 * (↑(s%m):ℝ) / m * π)
  rcases lt_or_gt_of_ne h2 with lo|hi
  · have h : (2:ℝ) * ↑(s%m) / m < 1 := (div_lt_one hm').mpr (by exact_mod_cast lo)
    have im : 0 < z.im := by
      unfold z
      rw [im_rot]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left Real.pi_pos h)
    exact .inl ⟨lo,div_pos (numerator_pos unit im.ne') im⟩
  have h : (1:ℝ) < 2 * ↑(s%m) / m := (one_lt_div hm').mpr (by exact_mod_cast hi)
  have b : (2:ℝ) * ↑(s%m) / m < 2 := (div_lt_iff₀ hm').mpr
    (mul_lt_mul_of_pos_left (by exact_mod_cast ht) (by norm_num))
  have im : z.im < 0 := by
    unfold z
    rw [im_rot]
    rw [← neg_pos,← Real.sin_two_pi_sub]
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (mul_lt_mul_of_pos_right b Real.pi_pos))
      (by linarith only [lt_mul_of_one_lt_left Real.pi_pos h])
  exact .inr ⟨not_lt.mpr hi.le,div_neg_of_pos_of_neg (numerator_pos unit im.ne) im⟩

variable {E : Type} [Field E] {i j : E →+* ℂ} {r t : ℝ}

theorem area_conjugate {ε : ℝ} (sign : ε = 1 ∨ ε = -1)
    (hi : Links i j Complex.I ((ε : ℂ) * Complex.I))
    (a : Links i j (step m) (step m ^ s)) (b : Links i j (step n) (step n ^ s))
    (c : Links i j r t) (area : m * slope (step m) = n * slope (step n) * r^2) :
    m * slope (step m ^ s) = n * slope (step n ^ s) * t^2 := by
  have p := (Links.nat m).mul (a.cot (rot_norm _) (unit_power _ _) sign hi)
  have q := ((Links.nat n).mul (b.cot (rot_norm _) (unit_power _ _) sign hi)).mul (c.pow 2)
  have area' : (m : ℂ) * ↑(slope (step m)) = n * ↑(slope (step n)) * (r:ℂ)^2 := by
    exact_mod_cast area
  have e := (p.congr area' rfl).unique q
  have d : m * (ε * slope (step m ^ s)) = n * (ε * slope (step n ^ s)) * t^2 := by
    exact_mod_cast e
  rcases sign with rfl|rfl <;> simpa using d

theorem opposite (hm : 3 ≤ m) (hn : 3 ≤ n) (cm : s.Coprime m) (cn : s.Coprime n)
    (diff : ¬(Upper m s ↔ Upper n s)) (t : ℝ) :
    m * slope (step m ^ s) ≠ n * slope (step n ^ s) * t^2 := by
  have p : 0 < (m:ℝ) := by positivity
  have q : 0 < (n:ℝ) := by positivity
  rcases slope_sign hm cm with ⟨u,x⟩|⟨u,x⟩ <;> rcases slope_sign hn cn with ⟨v,y⟩|⟨v,y⟩
  · exact (diff (iff_of_true u v)).elim
  · exact ((mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg q y).le (sq_nonneg t)).trans_lt (mul_pos p x)).ne'
  · exact ((mul_neg_of_pos_of_neg p x).trans_le
      (mul_nonneg (mul_pos q y).le (sq_nonneg t))).ne
  exact (diff (iff_of_false u v)).elim

/-- A field of rotations separating the scales whenever the upper
semicircles can be distinguished. No assumption on the ratio's sign. -/
theorem sign_separation (hm : 3 ≤ m) (hn : 3 ≤ n) (co : s.Coprime (4*(m*n)))
    (diff : ¬(Upper m s ↔ Upper n s))
    (area : m * slope (step m) = n * slope (step n) * r^2) :
    ∃ A : Subfield ℝ, 2 / (m:ℝ) ∈ allowed A ∧ 2 / (n:ℝ) ∈ allowed A ∧ r ∉ A := by
  have h : 0 < 4*(m*n) := by positivity
  obtain ⟨E,inst,i,j,z⟩ := pair h co
  have dm : m ∣ 4*(m*n) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have dn : n ∣ 4*(m*n) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have a := z.reduce h dm
  have b := z.reduce h dn
  have k := z.reduce h (dvd_mul_right 4 (m*n))
  rw [step_four] at k
  obtain ⟨ε,sign,hi⟩ := k.fourth
  refine ⟨realImage i j,Links.real_turn sign hi a (unit_power _ _),
    Links.real_turn sign hi b (unit_power _ _),?_⟩
  intro mem
  obtain ⟨t,c⟩ := mem_real.mp mem
  exact opposite hm hn (co.of_dvd_right dm) (co.of_dvd_right dn) diff t
    (area_conjugate sign hi a b c area)

end Conjugates
end
end PolygonDissection.Research.RowGraph
