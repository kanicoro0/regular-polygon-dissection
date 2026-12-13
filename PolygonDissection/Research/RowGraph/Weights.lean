import PolygonDissection.Research.CornerDeletion.Shares

/-! # Weights for the vertex side of the row inequality

The pure bound uses the mark parity supplied by a single shore. The
mixed bound is the earlier two-share Bézout lemma. -/
namespace PolygonDissection.Research.RowGraph
open Finset ReducedIncidence
open scoped Classical BigOperators
noncomputable section


def A (m : ℕ) := (m - 2).gcd 4
def W (m n : ℕ) := max (A m + A n) (m.gcd n)

theorem A_cases {m : ℕ} (hm : 3 ≤ m) :
    (m % 2 = 1 ∧ A m = 1 ∧ m.gcd 2 = 1) ∨
    (m % 4 = 0 ∧ A m = 2 ∧ m.gcd 2 = 2) ∨
    (m % 4 = 2 ∧ A m = 4 ∧ m.gcd 2 = 2) := by
  unfold A
  rw [Nat.gcd_comm (m-2),Nat.gcd_rec 4, Nat.gcd_comm m 2,Nat.gcd_rec 2 m]
  have cases : (m-2)%4 = 0 ∨ (m-2)%4 = 1 ∨ (m-2)%4 = 2 ∨ (m-2)%4 = 3 := by omega
  rcases cases with h|h|h|h
  · right; right; rw [h,show m%2=0 by omega]; exact ⟨by omega,by decide,by decide⟩
  · left; rw [h,show m%2=1 by omega]; exact ⟨rfl,by decide,by decide⟩
  · right; left; rw [h,show m%2=0 by omega]; exact ⟨by omega,by decide,by decide⟩
  · left; rw [h,show m%2=1 by omega]; exact ⟨rfl,by decide,by decide⟩

theorem gcd_two_le_A {m : ℕ} (hm : 3 ≤ m) : m.gcd 2 ≤ A m := by
  have := A_cases hm
  omega

/-- The only integral gap of size one compatible with an extremal
nondisk would require two odd hosts and slack in both pure weights. -/
theorem odd_budget {m n : ℕ} {k : ℤ} (hm : 3 ≤ m) (hn : 3 ≤ n) (w : W m n = m.gcd n)
    (one : 4*k - m - n - 4 + W m n = 1) :
    ¬ 2 ∣ m ∧ A m + A n < W m n := by
  have de : 2 ∣ m.gcd n ↔ 2 ∣ m ∧ 2 ∣ n := by
    exact ⟨fun h => ⟨dvd_trans h (Nat.gcd_dvd_left _ _),dvd_trans h (Nat.gcd_dvd_right _ _)⟩,
      fun h => Nat.dvd_gcd h.1 h.2⟩
  have maxed : A m + A n ≤ W m n := le_max_left _ _
  have ac := A_cases hm
  have bc := A_cases hn
  omega

theorem coefficients (m n : ℕ) :
    ∃ a b : ℝ, (A m : ℝ) ≤ a ∧ (A n : ℝ) ≤ b ∧ a + b = W m n ∧
    (A m + A n < W m n → (A m : ℝ) < a ∧ (A n : ℝ) < b) := by
  let t : ℝ := ((W m n : ℝ) - (A m + (A n : ℝ))) / 2
  have h : (A m : ℝ) + A n ≤ W m n := by
    exact_mod_cast (show A m + A n ≤ W m n from le_max_left _ _)
  refine ⟨A m + t, A n + t,?_,?_,?_,?_⟩
  · unfold t; linarith
  · unfold t; linarith
  · unfold t; ring
  · intro strict
    have lt : (A m : ℝ) + A n < W m n := by exact_mod_cast strict
    unfold t
    constructor <;> linarith

variable {m n r s : ℕ}

/-- A pure component carries either all or half of its shore. In the
small-weight cases its parity requires at least one odd segment. -/
theorem pure_cost (hm : 3 ≤ m) (hr : 0 < r) (le : r ≤ m) {z : ℤ}
    (eq : 2 * ((r : ℝ) / m) = z) {t : ℕ} (par : (r - z - t : ℤ) % 2 = 0)
    {a : ℝ} (ha : (A m : ℝ) ≤ a) :
    2 ≤ a * (r / (m : ℝ)) + t ∧
    ((A m : ℝ) < a → 2 < a * (r / (m : ℝ)) + t) := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hpos : 0 < (r : ℝ) / m := by positivity
  have hle : (r : ℝ) / m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast le)
  have zp : (0 : ℤ) < z := (Int.cast_pos (R := ℝ)).mp (by linarith)
  have zle : z ≤ 2 := by exact_mod_cast (show (z : ℝ) ≤ 2 by linarith)
  have base : 2 ≤ (A m : ℝ) * (r / (m : ℝ)) + t := by
    have ac := A_cases hm
    rcases (show z = 1 ∨ z = 2 by omega) with h|h
    · rw [h,Int.cast_one] at eq
      have half : 2 * r = m := by
        rw [← mul_div_assoc,div_eq_iff hm'.ne',one_mul] at eq
        exact_mod_cast eq
      have ar : 4 ≤ A m + 2*t := by omega
      have ar' : (4 : ℝ) ≤ A m + 2*(t : ℝ) := by exact_mod_cast ar
      rw [show (r : ℝ) / m = 1/2 by linarith]
      linarith
    · rw [h] at eq
      push_cast at eq
      have whole : r = m := by
        have one : (r : ℝ) / m = 1 := by linarith
        rw [div_eq_iff hm'.ne',one_mul] at one
        exact_mod_cast one
      have ar : 2 ≤ A m + t := by omega
      rw [show (r : ℝ) / m = 1 by linarith,mul_one]
      exact_mod_cast ar
  exact ⟨base.trans (add_le_add_right (mul_le_mul_of_nonneg_right ha hpos.le) _),
    fun gt => base.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right gt hpos) _)⟩

theorem mixed_cost (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : 0 < r) (hs : 0 < s)
    {z : ℤ} (eq : 2 * (r / (m : ℝ)) - 2 * (s / (n : ℝ)) = z)
    {a b : ℝ} (ha : (A m : ℝ) ≤ a) (hb : (A n : ℝ) ≤ b)
    (sum : a + b = W m n) :
    1 ≤ a * (r / (m : ℝ)) + b * (s / (n : ℝ)) ∧
    (m.gcd n < W m n → 1 < a * (r / (m : ℝ)) + b * (s / (n : ℝ))) := by
  have pm : 0 < (m : ℝ) := by positivity
  have pn : 0 < (n : ℝ) := by positivity
  have pos : 0 < min (r / (m : ℝ)) (s / (n : ℝ)) := lt_min (by positivity) (by positivity)
  have cost := CornerDeletion.share_bound (m := m) (n := n)
    (x := (r : ℝ) / m) (y := (s : ℝ) / n) (a := a) (b := b)
    (by omega) (by omega) (by positivity) (by positivity) (by positivity)
    ⟨r,by push_cast; rw [mul_div_cancel₀ _ pm.ne']⟩
    ⟨s,by push_cast; rw [mul_div_cancel₀ _ pn.ne']⟩ ⟨z,eq⟩
    ((Nat.cast_le.mpr (gcd_two_le_A hm)).trans ha)
    ((Nat.cast_le.mpr (gcd_two_le_A hn)).trans hb)
  rw [sum] at cost
  have h : (m.gcd n : ℝ) ≤ W m n := Nat.cast_le.mpr (le_max_right _ _)
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) pos.le)).trans cost,
    fun gt => (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr gt)) pos)).trans_le cost⟩

end
end PolygonDissection.Research.RowGraph
