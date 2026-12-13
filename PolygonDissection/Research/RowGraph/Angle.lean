import PolygonDissection.Research.CornerDeletion.LowerBound

/-! # The two shore surpluses of a union of vertex components -/
namespace PolygonDissection.Research.CornerDeletion
open LeafComponentBalance LeafTreeSupport Finset
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {u v : E → V} {P Q : Finset V} {w : E → ℝ} {turn : V → ℝ} {side : V → Bool}

omit [Fintype V] [DecidableEq V] in
theorem BipartiteAngles.mass_pos (a : BipartiteAngles u v w side P Q turn) (x) :
    0 < angleSum u v w x := by
  by_cases h : x ∈ P ∨ x ∈ Q
  · rw [a.corner x h]
    exact sub_pos.mpr (a.convex _ h).2
  push_neg at h
  rcases a.other _ h.1 h.2 with e|e <;> rw [e] <;> norm_num

omit [DecidableEq V] in
theorem BipartiteAngles.valence_pos (a : BipartiteAngles u v w side P Q turn) (x) :
    0 < degree u v x := by
  by_contra! small
  have z : angleSum u v w x = 0 := sum_eq_zero (fun i _ =>
    if_neg (fun inc => not_le_of_gt (degree_pos u v inc) small))
  exact (a.mass_pos x).ne z.symm

omit [Fintype V] in
theorem degree_total (s t : E → V) (C : Finset V) (hc : ∀ i, s i ∈ C ↔ t i ∈ C) :
    ∑ x ∈ C, degree s t x = 2 * (univ.filter (fun i => s i ∈ C)).card := by
  unfold degree
  rw [sum_comm]
  simp_rw [sum_add_distrib,sum_at_vertex]
  simp [← hc,sum_boole,two_mul]

/-- Count one incidence at a host corner or a straight mark, two
elsewhere. With genuine piece angles the remaining degree is nonnegative. -/
def shoreSurplus (u v : E → V) (P Q : Finset V) (w : E → ℝ)
    (side : V → Bool) (k : Bool) (x : V) : ℤ :=
  if side x = k then (degree u v x : ℤ) -
    (if x ∈ P ∨ x ∈ Q ∨ x ∈ marks u v P Q w then 1 else 2) else 0

theorem BipartiteAngles.surplus_nonneg (h : BipartiteAngles u v w side P Q turn)
    (g : ∀ e, w e ≠ 1 ∧ w e ≠ 2) (k : Bool) (x) :
    0 ≤ shoreSurplus u v P Q w side k x := by
  unfold shoreSurplus
  split
  · split
    · have := h.valence_pos x
      omega
    next p =>
      push_neg at p
      have := h.ordinary_degree g x p.1 p.2.1
      omega
  exact le_rfl

/-- Each straight mark or split host corner uses at least one unit.
The sets need not be closed under taking adjacent vertices. -/
theorem BipartiteAngles.sites_le_surplus (h : BipartiteAngles u v w side P Q turn)
    (g : ∀ e, w e ≠ 1 ∧ w e ≠ 2) (k : Bool) (C S : Finset V)
    (counted : ∀ y ∈ S, side y = k ∧ (y ∈ P ∨ y ∈ Q ∨ y ∈ marks u v P Q w) ∧
      2 ≤ degree u v y) :
    ((C ∩ S).card : ℤ) ≤ ∑ x ∈ C, shoreSurplus u v P Q w side k x := by
  rw [← filter_mem_eq_inter,← sum_boole]
  apply sum_le_sum
  intro x _
  split
  · next t =>
      obtain ⟨b,s,d⟩ := counted x t
      rw [shoreSurplus,if_pos b,if_pos s]
      omega
  exact h.surplus_nonneg g _ _

omit [Fintype V] in
theorem BipartiteAngles.shore_degree (h : BipartiteAngles u v w side P Q turn)
    (k : Bool) (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S) :
    (∑ x ∈ S, if side x = k then degree u v x else 0) =
      (univ.filter (fun e => u e ∈ S)).card := by
  rw [← sum_filter]
  unfold degree
  rw [sum_comm,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib,sum_at_vertex,sum_at_vertex]
  cases k <;> simp [h.srcSide,h.dstSide,closed]

/-- An exact Euler identity on *either* shore. The two sums differ by
the imbalance of exterior angles (in half-turns). It applies to arbitrary
convex corners. The vertex set can contain several components. -/
theorem BipartiteAngles.shore_surplus (h : BipartiteAngles u v w side P Q turn)
    (k : Bool) (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S) :
    2 * ((∑ x ∈ S, shoreSurplus u v P Q w side k x : ℤ) : ℝ) =
      ((S ∩ P).card : ℝ) + (S ∩ Q).card + (S ∩ marks u v P Q w).card -
        2 * chi u S + (if k then (1:ℝ) else -1) *
          ((∑ x ∈ S ∩ P, turn x) - ∑ x ∈ S ∩ Q, turn x) := by
  have point (x) :
      2 * (shoreSurplus u v P Q w side k x : ℝ) =
        2 * ((if side x = k then degree u v x else 0 : ℕ) : ℝ) - 2 +
          (if x ∈ P then 1 else 0) + (if x ∈ Q then 1 else 0) +
          (if x ∈ marks u v P Q w then 1 else 0) +
          (if k then (1:ℝ) else -1) * ((if x ∈ P then turn x else 0) -
            (if x ∈ Q then turn x else 0) + demand u v w x) := by
    rw [h.demand_eq]
    by_cases p : x ∈ P
    · have q : x ∉ Q := fun y => Bool.noConfusion ((h.left _ p).symm.trans (h.right _ y))
      cases k <;> simp [shoreSurplus,marks,h.left x p,p,q,h.corner x (.inl p)] <;> ring
    by_cases q : x ∈ Q
    · cases k <;> simp [shoreSurplus,marks,h.right x q,p,q,h.corner x (.inr q)] <;> ring
    rcases h.other x p q with e|e <;> cases k <;> cases b : side x <;>
      norm_num [shoreSurplus,marks,b,p,q,e] <;> ring
  have zero : ∑ x ∈ S, demand u v w x = 0 := by
    unfold demand
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [sum_sub_distrib,sum_at_vertex,sum_at_vertex]
    simp only [closed,sub_self]
  have eq := sum_congr (s₁ := S) rfl (fun x _ => point x)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← Nat.cast_sum,← Int.cast_sum,
    h.shore_degree k S closed,sum_boole,← sum_filter,filter_mem_eq_inter,zero,
    sum_const,nsmul_eq_mul] at eq
  rw [eq,chi,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  ring

/-- The difference between the two sums of host interior angles
(in half-turns) is congruent to the number of marks modulo two.
The subset can be any union of components. No regularity or common
angle unit is required. -/
theorem BipartiteAngles.interior_balance (h : BipartiteAngles u v w side P Q turn)
    (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S) :
    ∃ t : ℤ, (∑ x ∈ S ∩ P, (1 - turn x)) - (∑ x ∈ S ∩ Q, (1 - turn x)) =
      ((S ∩ marks u v P Q w).card : ℝ) + 2*t := by
  refine ⟨(∑ x ∈ S, shoreSurplus u v P Q w side false x) + chi u S -
    (S ∩ Q).card - (S ∩ marks u v P Q w).card,?_⟩
  have eq := h.shore_surplus false S closed
  rw [if_neg Bool.false_ne_true] at eq
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Int.cast_sub,Int.cast_add,
    Int.cast_natCast]
  linarith only [eq]

/-- Measure the interior angles on the two shores in units of π/d.
Only the corners present in the chosen components need to have the
specified angles. -/
theorem BipartiteAngles.angle_units (h : BipartiteAngles u v w side P Q turn)
    (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S) (d l r : ℤ)
    (hp : ∀ x ∈ S ∩ P, (d : ℝ) * (1 - turn x) = l)
    (hq : ∀ x ∈ S ∩ Q, (d : ℝ) * (1 - turn x) = r) :
    ∃ t : ℤ, ((S ∩ P).card : ℤ) * l - (S ∩ Q).card * r =
      d * ((S ∩ marks u v P Q w).card + 2*t) := by
  obtain ⟨t,e⟩ := h.interior_balance S closed
  refine ⟨t,Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← e,mul_sub,mul_sum,mul_sum,sum_eq_card_nsmul hp,sum_eq_card_nsmul hq]
  simp only [nsmul_eq_mul]

/-- The precise angle and mark congruence needed by RowGraph.Region.Valid.
The vertex set may comprise several original components. Absorption
may remove any even number of their marks. -/
theorem BipartiteAngles.region_angle (h : BipartiteAngles u v w side P Q turn)
    {m n : ℕ} (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S)
    (e : ℕ) (absorbed : (S ∩ marks u v P Q w).card % 2 = e % 2) :
    ∃ z : ℤ, 2 * ((S ∩ P).card / (m : ℝ)) - 2 * ((S ∩ Q).card / (n : ℝ)) = z ∧
      (((S ∩ P).card : ℤ) - (S ∩ Q).card - z - e) % 2 = 0 := by
  obtain ⟨t,eq⟩ := h.interior_balance S closed
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at eq
  rw [sum_regular_turn (S ∩ P) (fun x hx => hp x (mem_inter.mp hx).2),
    sum_regular_turn (S ∩ Q) (fun x hx => hq x (mem_inter.mp hx).2),
    mul_div_assoc,mul_div_assoc] at eq
  refine ⟨(S ∩ P).card - (S ∩ Q).card - (S ∩ marks u v P Q w).card - 2*t,?_,by omega⟩
  push_cast
  linarith only [eq]

end
end PolygonDissection.Research.CornerDeletion
