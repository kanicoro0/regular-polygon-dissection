import PolygonDissection.Research.RowGraph.ClassPartition
import PolygonDissection.Research.RowGraph.RowCost
import PolygonDissection.Research.RowGraph.BlockEstimate

/-! # Applying the sharp path costs at every connected block -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

local notation "M" => W.tally WalkData.marks
local notation "X" => W.crossings
local notation "C" => W.loops.card
local notation "L" => (W.sides false + W.sides true)
local notation "T" => W.toll
local notation "Y" => (W.oddEnds false + W.oddEnds true)
local notation "O" => W.oddCycles

include o in
theorem internal_cost (i : I) (a : ¬ W.Meets false) (b : ¬ W.Meets true) : 2 ≤ M := by
  have no (j : I) : ¬W.gap j := by
    intro g
    have e : W.Meets (W.kind j) :=
      (W.meets_port _).mpr ⟨(j,true),(W.join_eq _).mpr g,rfl⟩
    cases h : W.kind j <;> rw [h] at e
    · exact a e
    exact b e
  obtain ⟨_,_,_,_,_,_,j,_,m⟩ := o.folds i (fun j _ => no j)
  have pos : 0 < M := by
    rw [tally,W.total_marks]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,by rw [if_pos m];decide⟩
  have z := mt (W.sees o _).mpr a
  have t := mt (W.sees o _).mpr b
  have p := W.marks_mod o
  omega

include o in
theorem direct (irr : Irrational α) (conn : W.Connected) (i : I) : W.Bounds := by
  have x := (W.counted o false).1
  have inside := W.internal_cost o i
  have reserve := W.closed_price
  refine ⟨W.twice_sides o,x,W.sees o,W.marks_mod o,inside,?_,?_,?_⟩
  · intro loop
    have c := W.closed_count.1
    by_cases pos : W.Meets false ∨ W.Meets true
    · rcases pos with a|a <;> have := (W.loops_bound o conn a).1 <;> omega
    rw [W.sees o,W.sees o] at pos
    omega
  · unfold bill
    by_cases pos : W.Meets false ∨ W.Meets true
    · rcases pos with a|a <;> have := W.symmetric o conn irr a <;> omega
    obtain ⟨a,b⟩ := not_or.mp pos
    obtain ⟨ax,t⟩ := W.pure_count (fun c => a c.1)
    rw [ax,W.no_ends a,W.no_ends b,t]
    unfold circuits
    have am := inside a b
    have o' := W.odd_split
    have money := W.odd_le
    split
    · next p => have := W.odd_cycles_zero.mpr p.1; omega
    omega
  intro mix k
  have := W.side_cost o conn irr mix k
  omega

theorem cost_formula (b : W.Bounds) :
    W.tally WalkData.charge = 2 * (X + Y + O) := by
  have e : W.tally WalkData.charge = W.tally WalkData.crosses + 2 * W.tally WalkData.odd := by
    simp only [tally,WalkData.charge,sum_add_distrib,mul_sum]
  rw [e,b.cross,W.odd_split]
  omega

namespace Bounds
variable {W : Wiring I} (b : W.Bounds)
include b

/-- Under tight payment every clean shore is even. In the mixed
case both one-sided bounds must be tight simultaneously. -/
theorem even_of_clean {α : ℝ} (ordered : W.Ordered α) {k : Bool} (zero : W.Clean k) (none : W.EvenCycles)
    (eq : W.tally WalkData.charge = 2 * W.tally WalkData.marks) :
    4 ∣ W.tally (fun r => r.visits k) := by
  rw [b.ends]
  rw [W.cost_formula b] at eq
  have j := (W.odd_ends_zero _).mpr zero
  have o := W.odd_cycles_zero.mpr none
  have p := b.parity
  by_cases mix : W.Both
  · have i := b.shore mix false
    have h := b.shore mix true
    simp only [Bool.not_false,Bool.not_true] at i h
    have left := W.returns_le ordered false
    have right := W.returns_le ordered true
    cases k <;> omega
  have n := W.pure_count mix
  by_cases a : W.Meets k
  · have other : ¬W.Meets (!k) := by cases k <;> simp [Both,a] at mix ⊢ <;> exact mix
    have t := mt (b.rim _).mpr other
    have r := W.no_ends other
    cases k <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega
  have := mt (b.rim _).mpr a
  omega

theorem payment :
    W.tally WalkData.charge + (if W.Both ∧ W.crossings = 0 then 4 else 0) +
      (if W.EvenCycles ∧ W.Loop then 4 else 0) ≤ 2 * W.tally WalkData.marks := by
  rw [W.cost_formula b]
  have t := b.bound
  unfold bill toll circuits at t
  split_ifs at * <;> omega

theorem pays {α : ℝ} (o : W.Ordered α) : W.Pays := by
  have t := b.payment
  refine ⟨by omega,?_,?_⟩
  · intro even loop
    rw [if_pos (show W.EvenCycles ∧ W.Loop from ⟨even,loop⟩)] at t
    omega
  intro zero
  exact b.even_of_clean o (fun i _ => zero i) (fun i _ => zero i)

end Bounds

theorem bounds_part (o : W.Ordered α) (irr : Irrational α) (b : W.Block) :
    (W.part b).Bounds :=
  (W.part b).direct (W.ordered_part b o) irr (W.connected_part b) (W.inhabited b).some

end Wiring

end
end PolygonDissection.Research.RowGraph
