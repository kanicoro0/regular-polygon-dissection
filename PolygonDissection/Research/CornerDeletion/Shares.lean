import PolygonDissection.Research.CornerDeletion.Regular

/-! # The cost of one component carrying regular corners

The angle constraint allows only integral differences of twice the
corner shares. Bézout controls their common denominator. This argument
also records the gain on mixed components when the budget exceeds the gcd. -/

namespace PolygonDissection.Research.CornerDeletion
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {u v : E → V} {P Q : Finset V} {w : E → ℝ} {turn : V → ℝ}

/-- Integrality of total turn difference, without any connectivity
assumption and even if the deleted set is empty. -/
theorem CornerBalance.integral_turn (h : CornerBalance u v P Q w turn) :
    ∃ z : ℤ, (∑ x ∈ P, turn x) - (∑ x ∈ Q, turn x) = (z : ℝ) := by
  obtain ⟨z,hz⟩ := integral_sum (remaining u v P) (charge u v P w (oppositeTurn Q turn))
    (fun _ hc => charge_integral u v P w (oppositeTurn Q turn) h.away h.local_integral hc)
  rw [sum_charge _ _ _ _ _ h.away,h.total] at hz
  refine ⟨P.card - z,?_⟩
  push_cast
  linarith

theorem CornerBalance.component_turn (h : CornerBalance u v P Q w turn) (r : V) :
    ∃ z : ℤ, (∑ x ∈ component u v r ∩ P, turn x) -
      (∑ x ∈ component u v r ∩ Q, turn x) = (z : ℝ) := by
  obtain ⟨z,hz⟩ := (h.restrict r).integral_turn
  rw [sum_onComponent,sum_onComponent] at hz
  exact ⟨z,hz⟩

variable {m n : ℕ} {x y a b : ℝ}

/-- A positive number integral after scaling by either of two natural
numbers is at least the reciprocal of their gcd. -/
theorem one_le_gcd_mul (hm : 0 < m) (hx : 0 < x)
    (mx : ∃ i : ℤ, (m : ℝ) * x = i) (nx : ∃ j : ℤ, (n : ℝ) * x = j) :
    1 ≤ (m.gcd n : ℝ) * x := by
  obtain ⟨i,hi⟩ := mx
  obtain ⟨j,hj⟩ := nx
  have bez := congrArg (fun t : ℤ => (t : ℝ)) (Nat.gcd_eq_gcd_ab m n)
  dsimp at bez
  push_cast at bez
  have eq : (m.gcd n : ℝ) * x = ((i * m.gcdA n + j * m.gcdB n : ℤ) : ℝ) := by
    rw [bez]
    push_cast
    rw [← hi,← hj]
    ring
  have pos : 0 < (m.gcd n : ℝ) * x :=
    mul_pos (by exact_mod_cast Nat.gcd_pos_of_pos_left n hm) hx
  rw [eq] at pos ⊢
  have hz := Int.cast_pos.mp pos
  exact_mod_cast (show 1 ≤ i * m.gcdA n + j * m.gcdB n from hz)

private theorem ordered_share (hm : 0 < m) (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 < y)
    (mx : ∃ i : ℤ, (m : ℝ) * x = i) (ny : ∃ j : ℤ, (n : ℝ) * y = j)
    (diff : ∃ z : ℤ, 2 * y - 2 * x = (z : ℝ))
    (hb : (n.gcd 2 : ℝ) ≤ b) (order : x ≤ y) :
    1 ≤ (m.gcd n : ℝ) * x + b * (y - x) := by
  obtain ⟨z,hz⟩ := diff
  rcases hx.eq_or_lt with eq|pos
  · subst x
    have base := one_le_gcd_mul (n := 2) hn hy ny ⟨z,by push_cast; linarith⟩
    simpa using base.trans (mul_le_mul_of_nonneg_right hb hy.le)
  rcases order.eq_or_lt with rfl|lt
  · simpa using one_le_gcd_mul hm pos mx ny
  have zg : 1 ≤ z := (Int.cast_pos (R := ℝ)).mp (by linarith)
  have gap : 1 ≤ (z : ℝ) := by exact_mod_cast zg
  obtain ⟨i,hi⟩ := mx
  obtain ⟨j,hj⟩ := ny
  have small := one_le_gcd_mul (n := n) hm (show 0 < 2 * x by positivity)
    ⟨2*i,by push_cast; rw [←hi]; ring⟩
    ⟨2*j-n*z,by push_cast; rw [←hj,←hz]; ring⟩
  have bone : 1 ≤ b := le_trans (by exact_mod_cast Nat.gcd_pos_of_pos_left 2 hn) hb
  linarith [mul_le_mul_of_nonneg_right bone (sub_nonneg.mpr lt.le)]

/-- A single inequality covers pure and mixed components. The coefficient
of the minimum accounts for strictness on mixed components. There is no
upper bound on either share in this lemma. -/
theorem share_bound (hm : 0 < m) (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) (pos : 0 < x + y)
    (mx : ∃ i : ℤ, (m : ℝ) * x = i) (ny : ∃ j : ℤ, (n : ℝ) * y = j)
    (diff : ∃ z : ℤ, 2 * x - 2 * y = (z : ℝ))
    (ha : (m.gcd 2 : ℝ) ≤ a) (hb : (n.gcd 2 : ℝ) ≤ b) :
    1 + (a + b - m.gcd n) * min x y ≤ a * x + b * y := by
  rcases le_total x y with lo|lo
  · rw [min_eq_left lo]
    obtain ⟨z,hz⟩ := diff
    have h := ordered_share hm hn hx (by linarith : 0 < y) mx ny
      ⟨-z,by push_cast; linarith⟩ hb lo
    linarith
  · rw [min_eq_right lo,Nat.gcd_comm m n]
    linarith [ordered_share hn hm hy (by linarith : 0 < x) ny mx diff ha lo]

end
end PolygonDissection.Research.CornerDeletion
