import PolygonDissection.Research.RowGraph.TotalEstimate

/-! # Odd returns on one exterior

When the symmetric row bound has no slack and the closed
circuits have even mark counts, each rim with an odd number
of sides needs an odd return of its own.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

open Finset

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

theorem pays_part (b : W.Block) {α : ℝ} (o : W.Ordered α) (irr : Irrational α) : (W.part b).Pays :=
  (W.bounds_part o irr b).pays (W.ordered_part b o)

theorem tight_shore {α : ℝ} (o : W.Ordered α) (irr : Irrational α)
    {k : Bool} (zero : W.Clean k) (none : W.EvenCycles)
    (eq : W.tally WalkData.charge = 2 * W.tally WalkData.marks) :
    4 ∣ W.tally (fun r => r.visits k) := by
  rw [tally_parts,tally_parts,mul_sum] at eq
  have every := (sum_eq_sum_iff_of_le (fun b _ => (W.pays_part b o irr).bound)).mp eq
  rw [tally_parts]
  apply dvd_sum
  intro b hb
  exact (W.bounds_part o irr b).even_of_clean (W.ordered_part b o)
    (W.clean_part zero b) (W.even_part none b) (every b hb)

/-- Add all costs once. Every mixed component without crossings
costs two marks, independently of the extra cost for closed circuits. -/
theorem global_payment (h : ∀ b, (W.part b).Bounds) :
    W.tally WalkData.charge + 4 * W.taxes + (if W.EvenCycles ∧ W.Loop then 4 else 0) ≤
      2 * W.tally WalkData.marks := by
  have bound := W.total_le h
  have e : W.tally WalkData.charge = W.tally WalkData.crosses + 2 * W.tally WalkData.odd := by
    simp only [tally,WalkData.charge,sum_add_distrib,mul_sum]
  rw [e,W.twice_cross h,W.odd_split]
  unfold total at bound
  split
  · next z =>
    have := W.even_reserve z.1 z.2
    have := W.odd_cycles_zero.mpr z.1
    omega
  have := W.cycle_reserve
  omega

theorem pays {α : ℝ} (o : W.Ordered α) (irr : Irrational α) : W.Pays := by
  have g := W.global_payment (W.bounds_part o irr)
  refine ⟨by omega,?_,fun zero => W.tight_shore o irr (fun i _ => zero i) (fun i _ => zero i)⟩
  intro even loop
  rw [if_pos (show W.EvenCycles ∧ W.Loop from ⟨even,loop⟩)] at g
  omega

theorem simultaneous {α : ℝ} (o : W.Ordered α) (irr : Irrational α)
    (none : W.NoCrossing) (mix : ¬W.Separated) :
    W.tally WalkData.charge + 4 + (if W.EvenCycles ∧ W.Loop then 4 else 0) ≤
      2 * W.tally WalkData.marks := by
  have h := W.bounds_part o irr
  have := W.global_payment h
  have := W.total_mix h mix
  have := W.crossings_zero none
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
