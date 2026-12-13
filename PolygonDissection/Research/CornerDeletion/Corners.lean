import PolygonDissection.Research.CornerDeletion.CutAngle

/-! # Corner deletion for nonconstant exterior angles

The hypotheses below are local data on the incidence graph, in units of π.
They allow reflex *piece* angles, interior flat junctions and arbitrary
multiplicities. The opposite target has nonnegative exterior turns. The
deleted target only needs strictly positive interior angles. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafVDComponent LeafComponentBalance LeafTreeSupport
open scoped BigOperators Classical
noncomputable section

variable {V E : Type*} [Fintype E]
variable (u v : E → V) (P Q : Finset V) (w : E → ℝ) (turn : V → ℝ)

/-- Signed angle data for deleting the corners `P` and retaining `Q`.
Only the noncorner sums modulo one are used. -/
structure CornerBalance : Prop where
  disjoint : Disjoint P Q
  away : ∀ e, v e ∉ P
  positive : ∀ e, u e ∈ P → 0 < w e
  interior : ∀ x ∈ P, turn x < 1
  convex : ∀ x ∈ Q, 0 ≤ turn x
  first : ∀ x ∈ P, demand u v w x = 1 - turn x
  second : ∀ x ∈ Q, demand u v w x = turn x - 1
  ordinary : ∀ x ∉ P, x ∉ Q → ∃ z : ℤ, demand u v w x = (z : ℝ)

/-- Unsplit corners in the graph, counted by position. -/
def unsplit : Finset V := P.filter (fun x => degree u v x = 1)

variable {u v P Q w turn}

theorem CornerBalance.degree_pos [Fintype V] (h : CornerBalance u v P Q w turn) (x : V) (hx : x ∈ P) :
    0 < degree u v x := by
  by_contra! small
  have empty : demand u v w x = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have no : ¬ incident u v x e := fun inc => not_le_of_gt (LeafTreeSupport.degree_pos u v inc) small
    simp [show u e ≠ x from fun eq => no (.inl eq),show v e ≠ x from fun eq => no (.inr eq)]
  linarith [h.first x hx,h.interior x hx]

/-- Unsplit count versus the degree excess, with the exact equality
condition. A corner of degree at least three yields strict improvement. -/
theorem unsplit_bound (hd : ∀ x ∈ P, 0 < degree u v x) :
    (P.card : ℤ) - excess u v P ≤ (unsplit u v P).card ∧
    ((P.card : ℤ) - excess u v P = (unsplit u v P).card ↔ ∀ x ∈ P, degree u v x ≤ 2) := by
  have lower (x) (hx : x ∈ P) :
      (1 : ℤ) - ((degree u v x : ℤ) - 1) ≤ if degree u v x = 1 then 1 else 0 := by
    have := hd x hx
    split <;> omega
  have count : (∑ x ∈ P, if degree u v x = 1 then (1 : ℤ) else 0) = (unsplit u v P).card :=
    Finset.sum_boole _ _
  have diff : (∑ x ∈ P, ((1 : ℤ) - ((degree u v x : ℤ) - 1))) = (P.card : ℤ) - excess u v P := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [← count,← diff]
  refine ⟨Finset.sum_le_sum lower,(Finset.sum_eq_sum_iff_of_le lower).trans ?_⟩
  apply forall_congr'; intro x
  apply forall_congr'; intro hx
  have := hd x hx
  split <;> omega

variable [Fintype V] [DecidableEq V]

/-- Extend turns on the second target's corners by zero. -/
def oppositeTurn (Q : Finset V) (turn : V → ℝ) (x : V) : ℝ := if x ∈ Q then turn x else 0

omit [Fintype V] in
theorem CornerBalance.local_integral (h : CornerBalance u v P Q w turn) (x : V) (hx : x ∉ P) :
    ∃ z : ℤ, oppositeTurn Q turn x - demand u v w x = (z : ℝ) := by
  by_cases q : x ∈ Q
  · refine ⟨1,?_⟩
    rw [oppositeTurn,if_pos q,h.second x q,Int.cast_one]; ring
  · obtain ⟨z,hz⟩ := h.ordinary x hx q
    exact ⟨-z,by simp [oppositeTurn,q,hz]⟩

omit [Fintype V] in
theorem CornerBalance.turn_nonneg (h : CornerBalance u v P Q w turn) (x : V) :
    0 ≤ oppositeTurn Q turn x := by
  unfold oppositeTurn
  split
  · exact h.convex x (by assumption)
  · exact le_rfl

omit [Fintype V] in
theorem sum_oppositeTurn (C Q : Finset V) (turn : V → ℝ) :
    ∑ x ∈ C, oppositeTurn Q turn x = ∑ x ∈ C ∩ Q, turn x := by
  unfold oppositeTurn
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]

theorem CornerBalance.total (h : CornerBalance u v P Q w turn) :
    (∑ x ∈ P, demand u v w x) + ∑ x ∈ Pᶜ, oppositeTurn Q turn x =
      (P.card : ℝ) - (∑ x ∈ P, turn x) + ∑ x ∈ Q, turn x := by
  have sub : Q ⊆ Pᶜ := fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_right.mp h.disjoint hx)
  rw [Finset.sum_congr rfl h.first,sum_oppositeTurn,Finset.inter_eq_right.mpr sub,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]

/-- Convex corner deletion. The excess bound is sharp exactly when
every residual component is a tree of unit corrected cut angle. -/
theorem CornerBalance.excess_bound (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P) :
    (excess u v P : ℝ) ≤ (P.card : ℝ) - (∑ x ∈ P, turn x) + (∑ x ∈ Q, turn x) - euler V E ∧
    ((excess u v P : ℝ) = (P.card : ℝ) - (∑ x ∈ P, turn x) + (∑ x ∈ Q, turn x) - euler V E ↔
      ForestAfter u v P ∧ ∀ C ∈ remaining u v P, cutWeight u v P w C + ∑ x ∈ C ∩ Q, turn x = 1) := by
  have main := deletion_bound u v P w (oppositeTurn Q turn) h.away hits h.positive
    (fun x _ => h.turn_nonneg x) h.local_integral
  rw [h.total] at main
  simp only [charge,sum_oppositeTurn] at main
  rw [le_sub_iff_add_le,eq_sub_iff_add_eq,add_comm (excess u v P : ℝ)]
  exact main

theorem CornerBalance.unsplit_bound (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P) :
    (euler V E : ℝ) + (∑ x ∈ P, turn x) - (∑ x ∈ Q, turn x) ≤ (unsplit u v P).card := by
  have bound : (P.card : ℝ) - excess u v P ≤ (unsplit u v P).card := by
    exact_mod_cast (CornerDeletion.unsplit_bound h.degree_pos).1
  linarith [(h.excess_bound hits).1]

theorem CornerBalance.turn_lt_one_of_eq (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P)
    (eq : (excess u v P : ℝ) = (P.card : ℝ) - (∑ x ∈ P, turn x) + (∑ x ∈ Q, turn x) - euler V E)
    {C : Finset V} (hC : C ∈ remaining u v P) : ∑ x ∈ C ∩ Q, turn x < 1 := by
  have one := ((h.excess_bound hits).2.mp eq).2 C hC
  linarith [cutWeight_pos u v P w h.away hits h.positive hC]

end
end PolygonDissection.Research.CornerDeletion
