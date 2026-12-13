import PolygonDissection.Research.CornerDeletion.CornerBudget

/-! # Counting marks and the regular-polygon lower bound

The number of pieces enters through just one equation on the sum of edge
weights. The graph itself does not certify that equation or geometric
realizability. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafTreeSupport
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (u v : E → V) (P Q : Finset V) (w : E → ℝ)

/-- Straight totals away from the target corners. -/
def marks : Finset V :=
  Finset.univ.filter (fun x => x ∉ P ∧ x ∉ Q ∧ angleSum u v w x = 1)

variable {u v P Q w} {turn : V → ℝ} {side : V → Bool}

omit [DecidableEq V] in
theorem sum_angles (u v : E → V) (w : E → ℝ) (distinct : ∀ e, u e ≠ v e) :
    ∑ x, angleSum u v w x = 2 * ∑ e, w e := by
  unfold angleSum
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have split (x : V) : (if incident u v x e then w e else 0) =
      (if u e = x then w e else 0) + (if v e = x then w e else 0) := by
    by_cases h : u e = x
    · subst x; simp [incident,(distinct e).symm]
    simp [incident,h]
  simp_rw [split]
  simp [Finset.sum_add_distrib,two_mul]

/-- Double counting for arbitrary exterior turns. -/
theorem BipartiteAngles.total_angles (h : BipartiteAngles u v w side P Q turn) :
    2 * (∑ e, w e) = 2 * (Fintype.card V : ℝ) -
      (P.card + ∑ x ∈ P, turn x) - (Q.card + ∑ x ∈ Q, turn x) - (marks u v P Q w).card := by
  have ne (e) : u e ≠ v e :=
    fun eq => Bool.noConfusion ((h.srcSide e).symm.trans ((congrArg side eq).trans (h.dstSide e)))
  have atVertex (x : V) : angleSum u v w x =
      2 - (if x ∈ P then 1 + turn x else 0) - (if x ∈ Q then 1 + turn x else 0) -
        (if x ∈ marks u v P Q w then 1 else 0) := by
    by_cases hp : x ∈ P
    · have hq := Finset.disjoint_left.mp h.balance.disjoint hp
      simp [marks,hp,hq,h.corner x (.inl hp)]; ring
    by_cases hq : x ∈ Q
    · simp [marks,hp,hq,h.corner x (.inr hq)]; ring
    rcases h.other x hp hq with eq|eq <;> norm_num [marks,hp,hq,eq]
  have part (R : Finset V) :
      (∑ x, if x ∈ R then 1 + turn x else 0) = R.card + ∑ x ∈ R, turn x := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_add_distrib]
  rw [← sum_angles u v w ne]
  simp_rw [atVertex]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,part,part,
    Finset.sum_boole]
  simp [mul_comm]

/-- The two exterior turn totals and the piece angle total are the
only global angle inputs. The integer parameter can be signed. -/
theorem BipartiteAngles.euler_marks (h : BipartiteAngles u v w side P Q turn)
    (hp : ∑ x ∈ P, turn x = 2) (hq : ∑ x ∈ Q, turn x = 2)
    (k : ℤ) (loops : ∑ e, w e = (Fintype.card E : ℝ) - 2 * k) :
    2 * euler V E - (marks u v P Q w).card = (P.card : ℤ) + Q.card + 4 - 4 * k := by
  have sum := h.total_angles
  rw [hp,hq,loops] at sum
  unfold euler
  apply (show Function.Injective (fun x : ℤ => (x : ℝ)) from Int.cast_injective)
  push_cast
  linarith

/-- The corner-partition lower bound for a regular pair, including all
open-side and internal flat marks represented in the graph. -/
theorem BipartiteAngles.piece_bound (h : BipartiteAngles u v w side P Q turn)
    {m n : ℕ} (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (hm : 0 < m) (hn : 0 < n) (pm : P.card = m) (qn : Q.card = n)
    (trueAngle : ∀ e, w e ≠ 1 ∧ w e ≠ 2)
    (k : ℤ) (loops : ∑ e, w e = (Fintype.card E : ℝ) - 2 * k) :
    (m : ℤ) + n + 4 - 4 * k + (marks u v P Q w).card ≤
      2 * (max (m.gcd n) (m.gcd 2 + n.gcd 2) : ℕ) := by
  have tp : ∑ x ∈ P, turn x = 2 := by
    rw [sum_regular_turn P hp,pm,mul_div_cancel_right₀ _ (by positivity : (m : ℝ) ≠ 0)]
  have tq : ∑ x ∈ Q, turn x = 2 := by
    rw [sum_regular_turn Q hq,qn,mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ≠ 0)]
  have eq := h.euler_marks tp tq k loops
  rw [pm,qn] at eq
  have le := h.balance.euler_le_gcd hp hq hm hn pm qn (h.ordinary_degree trueAngle)
  omega

end
end PolygonDissection.Research.CornerDeletion
