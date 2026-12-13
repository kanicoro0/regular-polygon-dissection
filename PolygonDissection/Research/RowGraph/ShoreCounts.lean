import PolygonDissection.Research.RowGraph.WalkData

/-! # Separating odd returns on the two shores from odd closed circuits -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- Intrinsic counts on a wiring, independent of the chosen reading. -/
def sides (k : Bool) := W.tally (fun d => d.visits k) / 2
def crossings := W.tally WalkData.crosses / 2
def oddEnds (k : Bool) := W.tally (fun d => if 0 < d.visits k then d.odd else 0)
def oddCycles := W.tally (fun d => if d.Closed then d.odd else 0)
def toll : ℕ := if W.Both ∧ W.crossings = 0 then 1 else 0
def circuits := W.oddCycles + (if W.EvenCycles ∧ W.Loop then 2 else 0)
def bill := W.crossings + W.oddEnds false + W.oddEnds true + W.circuits + 2 * W.toll

theorem odd_split : W.tally WalkData.odd = W.oddEnds false + W.oddEnds true + W.oddCycles := by
  unfold oddEnds oddCycles tally
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  simp only [WalkData.Closed,WalkData.odd,WalkData.Mixed]
  split_ifs <;> omega

theorem odd_le : W.tally WalkData.odd ≤ W.tally WalkData.marks := by
  apply sum_le_sum
  intro c _
  unfold WalkData.odd
  split <;> omega

theorem odd_ends_zero (k) : W.oddEnds k = 0 ↔ W.Clean k := by
  unfold oddEnds tally
  constructor
  · intro h c t
    simpa [t] using (sum_eq_zero_iff.mp h c (mem_univ c))
  exact fun h => sum_eq_zero (fun i _ => by dsimp only; split; exact h _ ‹_›; rfl)

theorem odd_cycles_zero : W.oddCycles = 0 ↔ W.EvenCycles := by
  unfold oddCycles tally
  constructor
  · intro h c t
    simpa only [if_pos t] using (sum_eq_zero_iff.mp h c (mem_univ c))
  exact fun h => sum_eq_zero (fun i _ => by dsimp only; split; exact h _ ‹_›; rfl)

theorem no_ends {k} (n : ¬W.Meets k) : W.oddEnds k = 0 :=
  (W.odd_ends_zero k).mpr (fun c t => (n ⟨c,t⟩).elim)

theorem no_cross {k} (n : ¬W.Meets k) : W.NoCrossing := by
  intro c
  apply if_neg
  intro h
  exact n ⟨c,by cases k; exact h.1; exact h.2⟩

theorem crossings_zero (n : W.NoCrossing) : W.crossings = 0 := by
  simp [crossings,tally,n _]

theorem pure_count (n : ¬W.Both) : W.crossings = 0 ∧ W.toll = 0 := by
  rw [toll,if_neg (fun h => n h.1)]
  refine ⟨W.crossings_zero ?_,rfl⟩
  by_cases l : W.Meets false
  · exact W.no_cross (k := true) (fun t => n ⟨l,t⟩)
  exact W.no_cross l

theorem toll_pos (m : W.Both) : 1 ≤ W.crossings + W.toll := by
  rw [toll]
  split <;> simp_all only [true_and] <;> omega

theorem odd_of_single (nc : W.NoCrossing) (one : W.tally WalkData.marks = 1) :
    0 < W.tally WalkData.odd := by
  by_contra! n
  have even (c) (_ : c ∈ (univ : Finset W.cut.Class)) : 2 ∣ (W.record c).marks := by
    have p : (W.record c).odd ≤ W.tally WalkData.odd :=
      single_le_sum (f := fun j => (W.record j).odd) (fun _ _ => Nat.zero_le _) (mem_univ _)
    rw [WalkData.odd_eq _ (nc c)] at p
    omega
  have k : 2 ∣ W.tally WalkData.marks := dvd_sum even
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
