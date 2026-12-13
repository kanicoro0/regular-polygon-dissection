import PolygonDissection.Research.CornerDeletion.Shares
import Mathlib.Algebra.BigOperators.Field

/-! # Corner budget for a regular pair

Without row or boundary data one can already bound the Euler characteristic
by counting components carrying corners. Noncorner leaves must be excluded
for this step, but not for vertex deletion. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafTreeSupport LeafComponentRestriction LeafVDComponent
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {u v : E → V} {P Q : Finset V} {w : E → ℝ} {turn : V → ℝ} {side : V → Bool}
variable {m n : ℕ} {a b : ℝ}

omit [DecidableEq V] in
/-- An incidence sum of one or two cannot be carried by a single
true angle. No bipartition or positivity is needed for this fact. -/
theorem degree_of_straight_or_full (u v : E → V) (w : E → ℝ)
    (trueAngle : ∀ e, w e ≠ 1 ∧ w e ≠ 2) (x : V)
    (other : angleSum u v w x = 1 ∨ angleSum u v w x = 2) :
    2 ≤ degree u v x := by
  obtain ⟨e,he⟩ : ∃ e, incident u v x e := by
    by_contra! empty
    have zero : angleSum u v w x = 0 := by simp [angleSum,empty]
    rcases other with eq|eq <;> linarith
  have pos := degree_pos u v he
  by_contra! small
  have one : degree u v x = 1 := by omega
  have eq : angleSum u v w x = w e := by
    unfold angleSum
    rw [Finset.sum_eq_single e,if_pos he]
    · intro j _ ne
      exact if_neg fun hj => ne (degree_one_unique u v one hj he)
    · simp
  rw [eq] at other
  exact other.elim (trueAngle e).1 (trueAngle e).2

omit [DecidableEq V] in
theorem BipartiteAngles.ordinary_degree (h : BipartiteAngles u v w side P Q turn)
    (trueAngle : ∀ e, w e ≠ 1 ∧ w e ≠ 2) (x : V) (hp : x ∉ P) (hq : x ∉ Q) :
    2 ≤ degree u v x :=
  degree_of_straight_or_full u v w trueAngle x (h.other x hp hq)

theorem chi_nonpos_of_min_degree (u v : E → V) (r : V)
    (minDegree : ∀ x ∈ component u v r, 2 ≤ degree u v x) :
    chi u (component u v r) ≤ 0 := by
  have total := LeafComponentBalance.degree_excess_sum (src u v r) (dst u v r)
  have nonneg : 0 ≤ 2*(Fintype.card (CE u v r) : ℤ) - 2*(Fintype.card (CV u v r) : ℤ) := by
    rw [←total]
    apply Finset.sum_nonneg
    intro x _
    rw [degree_restrict]
    have hx := minDegree x.val ((mem_component ..).mpr x.property)
    omega
  rw [← euler_onComponent,euler]
  omega

omit [Fintype E] in
theorem sum_card_components (u v : E → V) (P : Finset V) :
    ∑ C ∈ components u v Finset.univ, (C ∩ P).card = P.card := by
  have sum := sum_components u v Finset.univ (fun _ => Finset.mem_univ _)
    (fun _ => Finset.mem_univ _) (fun x => if x ∈ P then 1 else (0 : ℕ))
  simpa only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id] using sum

/-- Bounds the Euler characteristic component by component, including
the surplus on mixed components. A corner-free component costs nothing. -/
theorem CornerBalance.chi_share (h : CornerBalance u v P Q w turn)
    (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (hm : 0 < m) (hn : 0 < n) (d : ∀ x ∉ P, x ∉ Q → 2 ≤ degree u v x)
    (ha : (m.gcd 2 : ℝ) ≤ a) (hb : (n.gcd 2 : ℝ) ≤ b) (r : V) :
    let C := component u v r
    let x := ((C ∩ P).card : ℝ) / m
    let y := ((C ∩ Q).card : ℝ) / n
    (chi u C : ℝ) + (a + b - m.gcd n) * min x y ≤ a * x + b * y := by
  let C := component u v r
  let x := ((C ∩ P).card : ℝ) / m
  let y := ((C ∩ Q).card : ℝ) / n
  change (chi u C : ℝ) + (a + b - m.gcd n) * min x y ≤ a * x + b * y
  have mpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have mx : (m : ℝ) * x = (C ∩ P).card := mul_div_cancel₀ _ mpos.ne'
  have ny : (n : ℝ) * y = (C ∩ Q).card := mul_div_cancel₀ _ npos.ne'
  by_cases pos : 0 < x + y
  · have turnDiff : ∃ z : ℤ, 2 * x - 2 * y = (z : ℝ) := by
      obtain ⟨z,hz⟩ := h.component_turn r
      rw [sum_regular_turn (C ∩ P) (fun i hi => hp i (Finset.mem_inter.mp hi).2),
        sum_regular_turn (C ∩ Q) (fun i hi => hq i (Finset.mem_inter.mp hi).2),
        mul_div_assoc,mul_div_assoc] at hz
      exact ⟨z,hz⟩
    have cost := share_bound hm hn hx hy pos
      ⟨(C ∩ P).card,by push_cast; exact mx⟩ ⟨(C ∩ Q).card,by push_cast; exact ny⟩ turnDiff ha hb
    have le : (chi u C : ℝ) ≤ 1 := by
      unfold C
      rw [chi_component]; push_cast; simp
    exact (add_le_add_right le _).trans cost
  · have xp : x = 0 := by linarith
    have yq : y = 0 := by linarith
    rw [xp,mul_zero] at mx
    rw [yq,mul_zero] at ny
    have emptyP : C ∩ P = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast mx.symm)
    have emptyQ : C ∩ Q = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast ny.symm)
    have le : chi u C ≤ 0 := by
      apply chi_nonpos_of_min_degree
      intro i hi
      apply d
      · intro hP
        exact Finset.not_mem_empty i (emptyP ▸ (Finset.mem_inter.mpr ⟨hi,hP⟩ : i ∈ C ∩ P))
      · intro hQ
        exact Finset.not_mem_empty i (emptyQ ▸ (Finset.mem_inter.mpr ⟨hi,hQ⟩ : i ∈ C ∩ Q))
    simp [xp,yq,le]

/-- Overlap of the two corner distributions on the set of components.
With m and n equal to the two totals this is one minus their total
variation distance. -/
def overlap (u v : E → V) (P Q : Finset V) (m n : ℕ) : ℝ :=
  ∑ C ∈ components u v Finset.univ,
    min ((C ∩ P).card / (m : ℝ)) ((C ∩ Q).card / (n : ℝ))

omit [Fintype E] in
theorem sum_shares (u v : E → V) (P : Finset V) (hm : 0 < m) (pm : P.card = m) :
    ∑ C ∈ components u v Finset.univ, (C ∩ P).card / (m : ℝ) = 1 := by
  rw [← Finset.sum_div,← Nat.cast_sum,sum_card_components,pm,div_self (by positivity)]

omit [Fintype E] in
theorem overlap_bounds (u v : E → V) (P Q : Finset V) (hm : 0 < m) (pm : P.card = m) (n : ℕ) :
    0 ≤ overlap u v P Q m n ∧ overlap u v P Q m n ≤ 1 := by
  exact ⟨Finset.sum_nonneg (fun _ _ => le_min (by positivity) (by positivity)),
    (Finset.sum_le_sum (fun _ _ => min_le_left _ _)).trans_eq (sum_shares u v P hm pm)⟩

omit [Fintype E] in
theorem overlap_zero_iff (u v : E → V) (P Q : Finset V) (hm : 0 < m) (hn : 0 < n) :
    overlap u v P Q m n = 0 ↔
      ∀ r, (component u v r ∩ P).card = 0 ∨ (component u v r ∩ Q).card = 0 := by
  have nonneg (C : Finset V) (_ : C ∈ components u v Finset.univ) :
      0 ≤ min ((C ∩ P).card / (m : ℝ)) ((C ∩ Q).card / (n : ℝ)) :=
    le_min (by positivity) (by positivity)
  rw [overlap,Finset.sum_eq_zero_iff_of_nonneg nonneg]
  constructor
  · intro h r
    have eq := h _ (Finset.mem_image_of_mem (component u v) (Finset.mem_univ r))
    by_contra! both
    have pos : 0 < min ((component u v r ∩ P).card / (m : ℝ))
        ((component u v r ∩ Q).card / (n : ℝ)) := by
      obtain ⟨p,q⟩ := both
      exact lt_min (by positivity) (by positivity)
    exact pos.ne' eq
  · intro h C hc
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hc
    rcases h r with e|e
    · simp only [e,Nat.cast_zero,zero_div]
      exact min_eq_left (by positivity)
    · simp only [e,Nat.cast_zero,zero_div]
      exact min_eq_right (by positivity)

omit [Fintype E] in
theorem overlap_one_iff (u v : E → V) (P Q : Finset V)
    (hm : 0 < m) (hn : 0 < n) (pm : P.card = m) (qn : Q.card = n) :
    overlap u v P Q m n = 1 ↔
      ∀ r, (component u v r ∩ P).card / (m : ℝ) = (component u v r ∩ Q).card / (n : ℝ) := by
  let X := fun C : Finset V => (C ∩ P).card / (m : ℝ)
  let Y := fun C : Finset V => (C ∩ Q).card / (n : ℝ)
  have left (C) (_ : C ∈ components u v Finset.univ) : min (X C) (Y C) ≤ X C := min_le_left _ _
  have right (C) (_ : C ∈ components u v Finset.univ) : min (X C) (Y C) ≤ Y C := min_le_right _ _
  constructor
  · intro eq r
    have p := (Finset.sum_eq_sum_iff_of_le left).mp (eq.trans (sum_shares u v P hm pm).symm)
    have q := (Finset.sum_eq_sum_iff_of_le right).mp (eq.trans (sum_shares u v Q hn qn).symm)
    have hr := Finset.mem_image_of_mem (component u v) (Finset.mem_univ r)
    exact (p _ hr).symm.trans (q _ hr)
  · intro h
    refine Eq.trans ?_ (sum_shares u v P hm pm)
    apply Finset.sum_congr rfl
    intro C hc
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hc
    exact min_eq_left (h r).le

section Budget

variable (h : CornerBalance u v P Q w turn)
variable (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
variable (hm : 0 < m) (hn : 0 < n) (pm : P.card = m) (qn : Q.card = n)
variable (d : ∀ x ∉ P, x ∉ Q → 2 ≤ degree u v x)
include h hp hq hm hn pm qn d

/-- Interpolate between the pure and proportional budgets using the
actual vertex components. This works in either order of the budgets. -/
theorem CornerBalance.euler_interpolation :
    (euler V E : ℝ) ≤ (1 - overlap u v P Q m n) * ↑(m.gcd 2 + n.gcd 2) +
      overlap u v P Q m n * m.gcd n := by
  let a : ℝ := m.gcd 2
  let b : ℝ := n.gcd 2
  have cost (C) (hC : C ∈ components u v Finset.univ) :
      (chi u C : ℝ) + (a + b - m.gcd n) *
        min ((C ∩ P).card / (m : ℝ)) ((C ∩ Q).card / (n : ℝ)) ≤
        a * ((C ∩ P).card / (m : ℝ)) + b * ((C ∩ Q).card / (n : ℝ)) := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hC
    exact h.chi_share hp hq hm hn d (le_refl a) (le_refl b) r
  have bound := Finset.sum_le_sum cost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Int.cast_sum,
    sum_chi u v _ (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _),
    Finset.card_univ,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    sum_shares u v P hm pm,sum_shares u v Q hn qn] at bound
  unfold a b at bound
  unfold overlap euler
  rw [Nat.cast_add]
  linarith

theorem CornerBalance.euler_le_gcd :
    euler V E ≤ (max (m.gcd n) (m.gcd 2 + n.gcd 2) : ℕ) := by
  have budget := h.euler_interpolation hp hq hm hn pm qn d
  obtain ⟨lo,hi⟩ := overlap_bounds u v P Q hm pm n
  let K : ℝ := ↑(max (m.gcd n) (m.gcd 2 + n.gcd 2))
  have left : (↑(m.gcd 2 + n.gcd 2) : ℝ) ≤ K := Nat.cast_le.mpr (le_max_right _ _)
  have right : (m.gcd n : ℝ) ≤ K := Nat.cast_le.mpr (le_max_left _ _)
  have le : (euler V E : ℝ) ≤ K := by
    linarith [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_left right lo]
  unfold K at le
  exact_mod_cast le

/-- Necessary equality conditions. When the budgets coincide the
interpolation alone does not force either extreme. -/
theorem CornerBalance.euler_extremal
    (eq : euler V E = (max (m.gcd n) (m.gcd 2 + n.gcd 2) : ℕ)) :
    (m.gcd n < m.gcd 2 + n.gcd 2 →
      ∀ r, (component u v r ∩ P).card = 0 ∨ (component u v r ∩ Q).card = 0) ∧
    (m.gcd 2 + n.gcd 2 < m.gcd n →
      ∀ r, (component u v r ∩ P).card / (m : ℝ) = (component u v r ∩ Q).card / (n : ℝ)) := by
  have budget := h.euler_interpolation hp hq hm hn pm qn d
  obtain ⟨lo,hi⟩ := overlap_bounds u v P Q hm pm n
  rw [eq,Int.cast_natCast] at budget
  constructor
  · intro lt
    apply (overlap_zero_iff u v P Q hm hn).mp
    rw [max_eq_right lt.le] at budget
    have gap : (m.gcd n : ℝ) < ↑(m.gcd 2 + n.gcd 2) := by exact_mod_cast lt
    by_contra ne
    linarith [mul_lt_mul_of_pos_left gap (lt_of_le_of_ne lo (Ne.symm ne))]
  · intro lt
    apply (overlap_one_iff u v P Q hm hn pm qn).mp
    rw [max_eq_left lt.le] at budget
    have gap : (↑(m.gcd 2 + n.gcd 2) : ℝ) < m.gcd n := by exact_mod_cast lt
    by_contra ne
    linarith [mul_lt_mul_of_pos_left gap (sub_pos.mpr (lt_of_le_of_ne hi ne))]

end Budget
end
end PolygonDissection.Research.CornerDeletion
