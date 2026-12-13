import PolygonDissection.Research.CornerDeletion.Deletion
import Mathlib.Tactic.Linarith

/-! # Quantized cuts after deleting sources

Weights and exterior turns are measured in units of π. The signed incidence
sum is outgoing minus incoming. Only deleted edges need positive weights.
The surviving local rule is an integral congruence. No bipartition of the
surviving graph or bound on its vertex degrees is required. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafComponentBalance
open scoped BigOperators Classical
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (u v : E → V) (D : Finset V) (w : E → ℝ) (turn : V → ℝ)

def cutWeight (C : Finset V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => u e ∈ D ∧ v e ∈ C), w e

/-- Each residual component must pay at least one unit. -/
def charge (C : Finset V) : ℝ := cutWeight u v D w C + ∑ x ∈ C, turn x

variable (away : ∀ e, v e ∉ D) (hits : MeetsEveryComponent u v D)
variable (pos : ∀ e, u e ∈ D → 0 < w e) (nonneg : ∀ x ∉ D, 0 ≤ turn x)
variable (integral : ∀ x ∉ D, ∃ z : ℤ, turn x - demand u v w x = (z : ℝ))

include away hits pos in
theorem cutWeight_pos {C : Finset V} (hC : C ∈ remaining u v D) :
    0 < cutWeight u v D w C := by
  obtain ⟨e,hu,hv⟩ := exists_cut u v D away hits hC
  exact Finset.sum_pos (fun i hi => pos i (Finset.mem_filter.mp hi).2.1)
    ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hv⟩⟩

include away in
/-- Cancellation takes place separately at every *occurrence* with
both endpoints in the component. -/
theorem demand_on_remaining {C : Finset V} (hC : C ∈ remaining u v D) :
    ∑ x ∈ C, demand u v w x = -cutWeight u v D w C := by
  unfold demand cutWeight
  rw [Finset.sum_comm,Finset.sum_filter,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib,sum_at_vertex,sum_at_vertex]
  by_cases he : u e ∈ D
  · have out : u e ∉ C := fun hx => Finset.mem_compl.mp (remaining_subset u v D away hC hx) he
    simp [he,out]
  · simp only [kept_iff u v D hC e he,he,false_and,if_false,sub_self,neg_zero]

/-- Integrality can be summed without fixing a single global choice
of the integer lifts. -/
theorem integral_sum {X : Type*} (S : Finset X) (f : X → ℝ)
    (h : ∀ x ∈ S, ∃ z : ℤ, f x = (z : ℝ)) :
    ∃ z : ℤ, (∑ x ∈ S, f x) = (z : ℝ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,ha⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    exact ⟨a+b,by rw [Finset.sum_insert hx,ha,hb,Int.cast_add]⟩

include away integral in
theorem charge_integral {C : Finset V} (hC : C ∈ remaining u v D) :
    ∃ z : ℤ, charge u v D w turn C = (z : ℝ) := by
  obtain ⟨z,hz⟩ := integral_sum C (fun x => turn x - demand u v w x)
    (fun x hx => integral x (Finset.mem_compl.mp (remaining_subset u v D away hC hx)))
  rw [Finset.sum_sub_distrib,demand_on_remaining u v D w away hC,sub_neg_eq_add,add_comm] at hz
  exact ⟨z,hz⟩

include away hits pos nonneg integral in
theorem charge_pos_int {C : Finset V} (hC : C ∈ remaining u v D) :
    ∃ z : ℤ, 0 < z ∧ charge u v D w turn C = (z : ℝ) := by
  have positive : 0 < charge u v D w turn C :=
    add_pos_of_pos_of_nonneg (cutWeight_pos u v D w away hits pos hC)
      (Finset.sum_nonneg (fun x hx => nonneg x (Finset.mem_compl.mp (remaining_subset u v D away hC hx))))
  obtain ⟨z,hz⟩ := charge_integral u v D w turn away integral hC
  rw [hz] at positive
  exact ⟨z,by exact_mod_cast positive,hz⟩

include away in
theorem sum_charge :
    ∑ C ∈ remaining u v D, charge u v D w turn C =
      (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x := by
  have each (C) (hC : C ∈ remaining u v D) :
      charge u v D w turn C = ∑ x ∈ C, (turn x - demand u v w x) := by
    rw [Finset.sum_sub_distrib,demand_on_remaining u v D w away hC,sub_neg_eq_add,add_comm]; rfl
  rw [Finset.sum_congr rfl each,sum_remaining u v D away,Finset.sum_sub_distrib]
  have eq := Finset.sum_add_sum_compl D (demand u v w)
  rw [demand_sum] at eq
  linarith

include away hits pos nonneg integral in
/-- The combinatorial and angular estimates meet at the exact number
of surviving components. Both directions of the equality test are included. -/
theorem remaining_le_angles :
    ((remaining u v D).card : ℝ) ≤ (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x ∧
    (((remaining u v D).card : ℝ) = (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x ↔
      ∀ C ∈ remaining u v D, charge u v D w turn C = 1) := by
  have le (C) (hC : C ∈ remaining u v D) : (1 : ℝ) ≤ charge u v D w turn C := by
    obtain ⟨z,hz,eq⟩ := charge_pos_int u v D w turn away hits pos nonneg integral hC
    rw [eq]
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  have count : (∑ _ ∈ remaining u v D, (1 : ℝ)) = (remaining u v D).card := by simp
  rw [← sum_charge u v D w turn away,← count]
  exact ⟨Finset.sum_le_sum le,(Finset.sum_eq_sum_iff_of_le le).trans
    (forall_congr' fun _ => forall_congr' fun _ => eq_comm)⟩

include away hits pos nonneg integral in
/-- Source deletion in its general form. -/
theorem deletion_bound :
    ((euler V E : ℝ) + excess u v D) ≤ (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x ∧
    ((euler V E : ℝ) + excess u v D = (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x ↔
      ForestAfter u v D ∧ ∀ C ∈ remaining u v D, charge u v D w turn C = 1) := by
  obtain ⟨lo,loEq⟩ := euler_le_remaining u v D away
  obtain ⟨hi,hiEq⟩ := remaining_le_angles u v D w turn away hits pos nonneg integral
  have low : (euler V E : ℝ) + excess u v D ≤ (remaining u v D).card := by exact_mod_cast lo
  refine ⟨low.trans hi,?_⟩
  rw [← loEq,← hiEq]
  constructor
  · intro eq
    exact ⟨by exact_mod_cast low.antisymm (hi.trans_eq eq.symm),hi.antisymm (eq.symm.trans_le low)⟩
  · rintro ⟨h,k⟩
    rw [← k]
    exact_mod_cast h

end
end PolygonDissection.Research.CornerDeletion
