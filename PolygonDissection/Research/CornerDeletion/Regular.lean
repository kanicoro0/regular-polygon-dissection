import PolygonDissection.Research.CornerDeletion.Bipartite

/-! # Regular polygon bounds, including a component of a larger graph

The counts in `regular_component` are computed on the original vertex
and edge occurrences. The restriction retains the full incident angle
and degree at each of the component's vertices. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafVDComponent LeafTreeSupport LeafComponentRestriction
open scoped BigOperators Classical
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {u v : E → V} {P Q : Finset V} {w : E → ℝ} {turn : V → ℝ} {side : V → Bool}
variable {m n : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem sum_regular_turn (P : Finset V) (h : ∀ x ∈ P, turn x = 2 / (m : ℝ)) :
    ∑ x ∈ P, turn x = 2 * (P.card : ℝ) / m := by
  rw [Finset.sum_eq_card_nsmul h,nsmul_eq_mul,← mul_div_assoc,mul_comm]

/-- This also works on a union of components all meeting the first target's
corners. A single nonempty connected component is the usual application. -/
theorem CornerBalance.regular (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P)
    (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ)) :
    (excess u v P : ℝ) ≤ (P.card : ℝ) - 2 * P.card / m + 2 * Q.card / n - euler V E ∧
    (euler V E : ℝ) + 2 * P.card / m - 2 * Q.card / n ≤ (unsplit u v P).card := by
  rw [← sum_regular_turn P hp,← sum_regular_turn Q hq]
  exact ⟨(h.excess_bound hits).1,h.unsplit_bound hits⟩

/-- Equality forces fewer than half the opposite corners in each tree. -/
theorem CornerBalance.regular_equality (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P)
    (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (hn : 0 < n)
    (eq : (excess u v P : ℝ) = (P.card : ℝ) - 2 * P.card / m + 2 * Q.card / n - euler V E) :
    ForestAfter u v P ∧ ∀ C ∈ remaining u v P,
      cutWeight u v P w C + 2 * (C ∩ Q).card / n = 1 ∧ 2 * (C ∩ Q).card < n := by
  rw [← sum_regular_turn P hp,← sum_regular_turn Q hq] at eq
  obtain ⟨forest,unit⟩ := (h.excess_bound hits).2.mp eq
  refine ⟨forest,?_⟩
  intro C hC
  have sum := sum_regular_turn (C ∩ Q) (fun x hx => hq x (Finset.mem_inter.mp hx).2)
  have lt := h.turn_lt_one_of_eq hits eq hC
  rw [sum,div_lt_one (by exact_mod_cast hn : 0 < (n : ℝ))] at lt
  exact ⟨by rw [← sum]; exact unit C hC,by exact_mod_cast lt⟩

section Restriction
variable (u v) (r : V)

omit [Fintype E] in
theorem sum_onComponent {M : Type*} [AddCommMonoid M] (A : Finset V) (f : V → M) :
    (∑ x ∈ onComponent u v r A, f x.val) = ∑ x ∈ component u v r ∩ A, f x := by
  apply Finset.sum_bij (fun x _ => x.val)
  · intro x hx
    exact Finset.mem_inter.mpr ⟨(mem_component ..).mpr x.property,(mem_onComponent ..).mp hx⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    obtain ⟨hc,ha⟩ := Finset.mem_inter.mp hx
    exact ⟨⟨x,(mem_component ..).mp hc⟩,(mem_onComponent ..).mpr ha,rfl⟩
  · intros; rfl

omit [Fintype E] in
theorem card_onComponent (A : Finset V) :
    (onComponent u v r A).card = (component u v r ∩ A).card := by
  simpa using sum_onComponent u v r A (fun _ => (1 : ℕ))

theorem excess_onComponent (A : Finset V) :
    excess (src u v r) (dst u v r) (onComponent u v r A) = excess u v (component u v r ∩ A) := by
  unfold excess
  simp_rw [degree_restrict]
  exact sum_onComponent u v r A (fun x => (degree u v x : ℤ) - 1)

theorem unsplit_onComponent (A : Finset V) :
    (unsplit (src u v r) (dst u v r) (onComponent u v r A)).card =
      (unsplit u v (component u v r ∩ A)).card := by
  unfold unsplit
  rw [Finset.card_filter,Finset.card_filter]
  simp_rw [degree_restrict]
  exact sum_onComponent u v r A (fun x => if degree u v x = 1 then 1 else 0)

theorem euler_onComponent :
    euler (CV u v r) (CE u v r) = chi u (component u v r) := by
  unfold euler chi
  rw [Fintype.card_subtype,Fintype.card_subtype]
  simp only [mem_component]
  rfl
end Restriction

/-- The vertex-deletion lemma of square-decagon-four §1, on the component
of any given vertex of the original bipartite multigraph. -/
theorem BipartiteAngles.regular_component (h : BipartiteAngles u v w side P Q turn)
    (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (z : V) (pos : 0 < (component u v z ∩ P).card) :
    let C := component u v z
    let r := (C ∩ P).card
    let s := (C ∩ Q).card
    (excess u v (C ∩ P) : ℝ) ≤ (r : ℝ) - 2 * r / m + 2 * s / n - chi u C ∧
    (chi u C : ℝ) + 2 * r / m - 2 * s / n ≤ (unsplit u v (C ∩ P)).card := by
  rw [← card_onComponent] at pos
  have hits := component_meets u v z _ (Finset.card_pos.mp pos)
  have bound := (h.balance.restrict z).regular hits
    (fun x hx => hp _ ((mem_onComponent ..).mp hx))
    (fun x hx => hq _ ((mem_onComponent ..).mp hx))
  rw [excess_onComponent,unsplit_onComponent,euler_onComponent,card_onComponent,card_onComponent] at bound
  exact bound

end
end PolygonDissection.Research.CornerDeletion
