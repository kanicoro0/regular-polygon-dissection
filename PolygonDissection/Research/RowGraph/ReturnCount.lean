import PolygonDissection.Research.RowGraph.RowEuler

/-! # Counting returns and closed walks without a reading -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

/-- All paths avoiding the other shore, including closed ones. -/
def confined (k : Bool) := univ.filter fun c => (W.record c).visits (!k) = 0

def loops := univ.filter fun c => (W.record c).Closed

theorem in_confined (c k) : c ∈ W.confined k ↔ (W.record c).visits (!k) = 0 := by
  simp [confined]

theorem in_loops (c) : c ∈ W.loops ↔ (W.record c).Closed := by simp [loops]

theorem has_loop : W.Loop ↔ 0 < W.loops.card := by
  simp only [Loop,card_pos,Finset.Nonempty,W.in_loops]

theorem last_visit (c) (k) (hc : c ∈ W.confined k) (u : ¬(W.record c).Closed) :
    (W.record c).visits k = 2 := by
  have eq := (W.visit_count c).resolve_left u
  rw [W.in_confined] at hc
  cases k <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

theorem closed_count : W.oddCycles ≤ W.loops.card ∧
    (W.oddCycles = 0 → ∀ c ∈ W.loops, (W.record c).marks % 2 = 0) := by
  refine ⟨?_,fun z c m => ?_⟩
  · rw [loops,card_eq_sum_ones,sum_filter]
    apply sum_le_sum
    intro c _
    simp only [WalkData.odd]
    split_ifs <;> omega
  have u := (W.in_loops c).mp m
  have k := W.odd_cycles_zero.mp z c u
  rw [WalkData.odd,if_neg (fun v => (Nat.ne_of_gt v.1) u.1)] at k
  exact k

theorem signs_count (k) :
    W.oddEnds k + W.loops.card ≤ (W.confined k).card ∧
    (W.oddEnds k + W.loops.card = (W.confined k).card → W.oddCycles = 0 →
      ∀ c ∈ W.confined k, (W.record c).marks % 2 = if (W.record c).Closed then 0 else 1) := by
  let r := W.record
  have le (c : F) (_ : c ∈ univ) :
      (if 0 < (r c).visits k then (r c).odd else 0) +
        (if (r c).Closed then 1 else 0) ≤
        if (r c).visits (!k) = 0 then 1 else 0 := by
    simp only [WalkData.Closed,WalkData.odd,WalkData.Mixed]
    cases k <;> simp only [Bool.not_true,Bool.not_false] <;> split_ifs <;> omega
  simp only [oddEnds,tally,loops,confined,card_eq_sum_ones,sum_filter,← sum_add_distrib]
  refine ⟨sum_le_sum le,fun eq z c m => ?_⟩
  split
  · next u => exact W.closed_count.2 z c ((W.in_loops _).mpr u)
  next n =>
    have pos := W.last_visit c k m n
    have h := (sum_eq_sum_iff_of_le le).mp eq c (mem_univ _)
    have zero := (mem_filter.mp m).2
    have pure : ¬(W.record c).Mixed := by
      unfold WalkData.Mixed
      cases k <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
    simpa only [r,n,pos,zero,pure,WalkData.odd,if_false,if_true,add_zero,
      show (0:ℕ) < 2 by decide] using h

include o
theorem twice_sides (k) : W.tally (fun d => d.visits k) = 2 * W.sides k := by
  rw [W.gap_visits o,W.gaps_card o]

theorem counted (k) :
    W.tally WalkData.crosses = 2 * W.crossings ∧
    (W.confined k).card + W.crossings = W.loops.card + W.sides k := by
  have balance : 2 * (W.confined k).card + W.tally WalkData.crosses =
      2 * W.loops.card + W.tally (fun d => d.visits k) := by
    simp only [tally,loops,confined,card_eq_sum_ones,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    have h := W.visit_count c
    unfold WalkData.Closed at h
    unfold WalkData.Closed WalkData.crosses WalkData.Mixed
    cases k <;> simp only [Bool.not_false,Bool.not_true] <;> split_ifs <;> omega
  rw [W.twice_sides o] at balance
  unfold crossings
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
