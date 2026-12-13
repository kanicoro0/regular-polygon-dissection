import PolygonDissection.Research.RowGraph.ShorePin

/-! # Both sharp inequalities from a relative rank estimate

The excess beyond the minimum has even size. At the minimum, if
there is at most one pair of crossings and no odd closed circuit,
every occupied shore must have an even-marked return. -/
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

theorem closed_price : W.circuits + O ≤ 2 * C := by
  have h := W.closed_count.1
  unfold circuits
  split
  · next s =>
    have z := W.odd_cycles_zero.mpr s.1
    have := W.has_loop.mp s.2
    omega
  omega

theorem odd_total (zero : W.NoCrossing) : (Y + O) % 2 = M % 2 := by
  rw [← W.odd_split]
  exact (congrArg (fun n : ℕ => n % 2) (sum_congr rfl (fun c _ => WalkData.odd_eq _ (zero c)))).trans
    (sum_nat_mod univ 2 (fun c => (W.record c).marks)).symm

include o

theorem returns_le (k) : X + W.oddEnds k ≤ W.sides k := by
  have := (W.counted o k).2
  have := (W.signs_count k).1
  omega

theorem cross_eq_zero (z : X = 0) : W.NoCrossing := by
  have e : W.tally WalkData.crosses = 0 := by rw [(W.counted o false).1,z,mul_zero]
  exact fun c => sum_eq_zero_iff.mp e c (mem_univ _)

variable (conn : W.Connected) (irr : Irrational α)
include conn irr

theorem minimum_cost {k} (m : W.Meets k) :
    2 * C + L + 2*T ≤ M + 2 ∧
    (2 * C + L + 2*T = M + 2 → X + T ≤ 1 → O = 0 →
      ∀ j, W.Meets j → X + W.oddEnds j < W.sides j) := by
  have other (j) (p : W.Meets j) : W.Both ↔ W.Meets (!j) := by
    cases j <;> simp [Both,p]
  constructor
  · have rank := (W.loops_bound o conn m).1
    have pins := (W.shore_bound o conn m).1
    rw [toll]
    split
    · next h => rw [if_pos ((other k m).mp h.1)] at pins; omega
    omega
  intro low few even j present
  rw [add_comm]
  apply (W.shore_bound o conn present).2 _ even irr
  by_cases b : W.Both
  · rw [if_pos ((other _ present).mp b)]
    have z := W.toll_pos b
    omega
  rw [if_neg (mt (other _ present).mpr b)]
  have := W.pure_count b
  omega

theorem symmetric {k} (m : W.Meets k) :
    X + Y + 2 * C + 2 * T ≤ M + O := by
  obtain ⟨cost,exit⟩ := W.minimum_cost o conn irr m
  have a := W.returns_le o false
  have b := W.returns_le o true
  have par := W.marks_mod o
  have even (z : X = 0) := W.odd_total (W.cross_eq_zero o z)
  have miss (eq : 2 * C + L + 2*T = M + 2) (small : X ≤ 1) (e : O = 0) :
      2*X + Y < L := by
    have few : X + T ≤ 1 := by unfold toll; split_ifs <;> omega
    have := exit eq few e k m
    cases k <;> omega
  omega

theorem side_cost (m : W.Both) (k : Bool) :
    W.sides (!k) + W.oddEnds k + 2 * C + T ≤ M + O := by
  have p : W.Meets k := by cases k;exact m.1;exact m.2
  obtain ⟨cost,exit⟩ := W.minimum_cost o conn irr p
  have a := W.returns_le o k
  have par := W.marks_mod o
  have split : W.sides (!k) + W.sides k = L := by cases k <;> simp [add_comm]
  have miss (eq : 2 * C + L + 2*T = M + 2) (few : X + T ≤ 1) (e : O = 0) :=
    exit eq few e k p
  have := W.toll_pos m
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
