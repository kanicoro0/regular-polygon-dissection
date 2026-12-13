import PolygonDissection.Research.RowGraph.ShoreCounts

/-! # Both row estimates on components of the actual pairing -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- Consequences of a connected, ordered row component, expressed
entirely in terms of the original endpoints and their pairing. -/
structure Bounds : Prop where
  ends (k) : W.tally (fun d => d.visits k) = 2 * W.sides k
  cross : W.tally WalkData.crosses = 2 * W.crossings
  rim (k) : W.Meets k ↔ 0 < W.sides k
  parity : W.tally WalkData.marks % 2 = (W.sides false + W.sides true) % 2
  inside : ¬ W.Meets false → ¬ W.Meets true → 2 ≤ W.tally WalkData.marks
  loop : 0 < W.oddCycles → W.sides false + W.sides true ≤ W.tally WalkData.marks
  bound : W.bill ≤ W.tally WalkData.marks
  shore : W.Both → ∀ k, W.sides (!k) + W.oddEnds k + W.circuits + W.toll ≤ W.tally WalkData.marks

namespace Bounds
variable {W : Wiring I} (b : W.Bounds)
include b

theorem mixing (m : W.Both) : 2 ≤ W.tally WalkData.marks := by
  have i := b.shore m false
  have j := b.shore m true
  have l := (b.rim false).mp m.1
  have r := (b.rim true).mp m.2
  simp only [Bool.not_false,Bool.not_true] at i j
  have t := b.parity
  omega

theorem small (m : W.Both) (ls : 2 ∣ W.sides false) (rs : 2 ∣ W.sides true)
    (q : W.tally WalkData.marks ≤ 2) :
    0 < W.crossings ∧ W.oddEnds false = 0 ∧ W.oddEnds true = 0 ∧ W.circuits = 0 := by
  have i := b.shore m false
  have j := b.shore m true
  have l := (b.rim false).mp m.1
  have r := (b.rim true).mp m.2
  simp only [Bool.not_false,Bool.not_true] at i j
  have := W.toll_pos m
  omega

theorem singleton (n : ¬W.Meets false) (me : W.Meets true)
    (q : W.tally WalkData.marks = 1) (y : W.oddEnds true = 0) :
    W.sides true = 1 ∧ 0 < W.oddCycles := by
  have h := W.odd_of_single (W.no_cross n) q
  rw [W.odd_split,W.no_ends n,y] at h
  have s := (b.rim true).mp me
  have k := b.loop (by omega)
  omega

theorem one_side (m : W.Both) (eq : W.bill = W.tally WalkData.marks)
    (y : W.oddEnds true = 0) (unit : W.crossings + W.toll = 1) :
    W.sides true = 1 := by
  have side := b.shore m false
  rw [Bool.not_false] at side
  have l := (b.rim true).mp m.2
  unfold bill at eq
  omega

end Bounds

end Wiring

end
end PolygonDissection.Research.RowGraph
