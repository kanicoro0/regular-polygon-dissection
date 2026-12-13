import PolygonDissection.Research.RowGraph.GroundedRows

/-! # Signed transport on unoriented path classes

The constant in the sign equation is picked up once per band,
including both hits of a loop. Counting the interval ends over ℕ
before passing to bits lets us divide by two without making any
choice of entrances. -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


theorem weighted_fibre {X Y K : Type*} [Fintype X] [Fintype Y] [Semiring K]
    (v : X → Y) (a : X → ℕ) (q : Y → K) :
    ∑ y, (fibre v a y : K) * q y = ∑ x, (a x : K) * q (v x) := by
  simp only [fibre,Nat.cast_sum,sum_mul]
  rw [← sum_fiberwise (univ : Finset X) v (fun x => (a x : K) * q (v x))]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j h => by rw [(mem_filter.mp h).2]

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "F" => W.cut.Class

theorem gap_ports (q : F → ℕ) :
    ∑ i, (if W.gap i then q (W.cut.cls (i,true)) + q (W.cut.cls (W.next i,false)) else 0) =
      2 * ∑ c, if (W.record c).Closed then 0 else q c := by
  have all (c) : ((W.record c).visits false + (W.record c).visits true) * q c =
      2 * (if (W.record c).Closed then 0 else q c) := by
    rcases W.visit_count c with h|h
    · rw [h.1,h.2,if_pos h]; simp
    have n : ¬(W.record c).Closed := by unfold WalkData.Closed; omega
    rw [h,if_neg n]
  rw [mul_sum,← sum_congr rfl (fun c (_ : c ∈ univ) => all c)]
  have weighted (k) : ∑ c, (W.record c).visits k * q c =
      ∑ d, if W.join d = d ∧ W.kind d.1 = k then q (W.cut.cls d) else 0 := by
    simpa only [record,Nat.cast_id,ite_mul,one_mul,zero_mul] using
      weighted_fibre W.cut.cls (fun d => if W.join d = d ∧ W.kind d.1 = k then 1 else 0) q
  simp only [add_mul,sum_add_distrib,weighted]
  rw [← sum_add_distrib,W.port_sum]
  apply sum_congr rfl
  intro i _
  have r : W.join (i,true) = (i,true) ↔ W.gap i := W.join_eq _
  have l : W.join (W.next i,false) = (W.next i,false) ↔ W.gap i := by
    rw [W.join_eq,Track.node]
    simp
  simp only [l,r]
  cases W.kind i <;> cases W.kind (W.next i) <;> by_cases t : W.gap i <;> simp [t]

end Wiring

namespace Bands
variable {I E : Type*} [Fintype I] [Fintype E] {W : Wiring I} (g : Bands W E)
local notation "F" => W.cut.Class

theorem strand_count (q : F → ℕ) :
    ∑ e, (q (g.strand e false) + q (g.strand e true)) =
      (∑ i, if W.gap i then 0 else q (W.cut.cls (i,true))) +
        ∑ c, if (W.record c).Closed then 0 else q c := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add,← W.gap_ports q,mul_sum,mul_sum]
  have u := g.double_count (fun _ => 1) q
  simp only [one_mul] at u
  rw [show (2:ℕ) = 1 + 1 by rfl]
  rw [u,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : W.gap i
  · simp [h]
  rw [W.class_step h,if_neg h,if_neg h]
  omega

theorem twist_sum {α : ℝ} (o : W.Ordered α) (q : F → Bit) :
    ∑ e, g.twist e * (q (g.strand e false) + q (g.strand e true)) =
      ∑ c, (((W.record c).marks : Bit) * q c + if (W.record c).Closed then 0 else q c) := by
  have bands := congrArg (fun n : ℕ => (n : Bit)) (g.strand_count (fun c => (q c).val))
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,ZMod.natCast_zmod_val] at bands
  simp only [twist,add_assoc (1 : Bit),add_mul (1 : Bit),one_mul]
  rw [sum_add_distrib,bands,g.double_count W.neg,add_right_comm, sum_add_distrib (s := (univ : Finset F))]
  congr 1
  have h := weighted_fibre (fun i => W.cut.cls (i,true)) (fun i => if W.mark i then 1 else 0) q
  change (∑ c, ((W.record c).marks : Bit) * q c) = _ at h
  rw [h,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases m : W.gap i
  · have e := o.rim i m
    simp [Track.mark,m,(e _ .rfl).1,(e _ (sameCycle_apply_right.mpr .rfl)).1]
  rw [W.class_step m]
  have bit (a b x : Bit) : x + (a*x + b*x) = ((if a = b then (1:ℕ) else 0) : Bit) * x := by
    revert a b x; decide
  simpa only [Track.mark,m,not_false_eq_true,and_true,if_false,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    bit (W.neg i) (W.neg (W.next i)) (q (W.cut.cls (i,true)))

/-- Relative rank and its equality obstruction, before using any
irrationality or even the actual lengths of the matched intervals. -/
theorem test {α : ℝ} (o : W.Ordered α) (h : W.Connected)
    (A : Finset (Cycles W.next)) (B : Finset F)
    (a : ∃ i, i ∉ A) (b : ∃ c, c ∉ B)
    (compatible : ∀ i, W.gap i → cycle W.next i ∈ A →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
        W.cut.cls (i,true) = W.cut.cls (W.next i,false)) :
    A.card + B.card ≤ Fintype.card E ∧
    (A.card + B.card = Fintype.card E →
      (∀ c ∈ B, (W.record c).marks % 2 = if (W.record c).Closed then 0 else 1) →
      ∃ p : Cycles W.next → Bit, (∀ i ∉ A, p i = 0) ∧
        ∀ e, p (g.row (e,false)) + p (g.row (e,true)) = g.twist e) := by
  obtain ⟨le,eq⟩ := g.relative o h A B a b compatible
  refine ⟨le,fun sat par => eq sat ?_⟩
  intro q off
  rw [g.twist_sum o]
  apply sum_eq_zero
  intro c _
  by_cases u : c ∈ B
  · have k : ((W.record c).marks : Bit) = if (W.record c).Closed then 0 else 1 := by
      apply (ZMod.val_injective _)
      rw [ZMod.val_natCast]
      rw [par c u]
      split <;> decide
    rw [k]
    split
    · simp
    rw [one_mul,CharTwo.add_self_eq_zero]
  simp [off c u]

end Bands

end
end PolygonDissection.Research.RowGraph
