import PolygonDissection.Research.RowGraph.TotalEstimate
import PolygonDissection.Research.RowGraph.SplitRows

/-! # Sum the one-sided cost over the blocks that meet the first rim -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

def leftBlocks := univ.filter (fun b => (W.part b).Meets false)
def rightOnly := univ \ W.leftBlocks
def leftReserve := ∑ b ∈ W.leftBlocks, (W.part b).circuits
def rightExcess := ∑ b ∈ W.rightOnly, ((W.part b).tally WalkData.marks - (W.part b).sides true)

theorem in_left {b} : b ∈ W.leftBlocks ↔ (W.part b).Meets false := by simp [leftBlocks]
theorem in_right {b} : b ∈ W.rightOnly ↔ ¬(W.part b).Meets false := by
  simp [rightOnly,leftBlocks]

def paysLeft := W.sides true + W.oddEnds false + W.leftReserve + W.taxes + W.rightExcess

def TightRight : Prop := ∀ b ∈ W.rightOnly, (W.part b).sides true = (W.part b).tally WalkData.marks

def OneSided : Prop :=
  W.sides true + W.oddEnds false + W.circuits + W.toll = W.tally WalkData.marks

variable {α : ℝ} (o : W.Ordered α) (sp : W.AllSplit true)
    (h : ∀ b, (W.part b).Bounds)

include h

theorem even_excess : 2 ∣ W.rightExcess := by
  apply dvd_sum
  intro b m
  have z : (W.part b).sides false = 0 := Nat.eq_zero_of_not_pos
    (mt ((h b).rim false).mpr (W.in_right.mp m))
  have eq := (h b).parity
  omega

include o sp
omit h in
theorem exact_right (e : W.rightExcess = 0) : W.TightRight := by
  intro b m
  have z := sum_eq_zero_iff.mp e b m
  have := ((W.part b).split_cost (W.ordered_part b o) (sp.restrict b)).1
  omega

theorem left_account :
    W.paysLeft ≤ W.tally WalkData.marks ∧ (W.paysLeft = W.tally WalkData.marks →
      ∀ b ∈ W.leftBlocks, (W.part b).OneSided) := by
  let l (b) := (W.part b).sides true + (W.part b).oddEnds false + (W.part b).toll +
    (if b ∈ W.leftBlocks then (W.part b).circuits else 0) +
    (if b ∈ W.rightOnly then (W.part b).tally WalkData.marks - (W.part b).sides true else 0)
  have total : ∑ b, l b = W.paysLeft := by
    simp only [l,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,W.sum_sides h,
      W.sum_odd_ends,paysLeft,taxes,leftReserve,rightExcess]
    omega
  have left (b) (m : b ∈ W.leftBlocks) : l b =
      (W.part b).sides true + (W.part b).oddEnds false + (W.part b).circuits + (W.part b).toll := by
    have n : b ∉ W.rightOnly := fun t => (W.in_right.mp t) (W.in_left.mp m)
    simp only [l,if_pos m,if_neg n]
    omega
  have budget (b) (_ : b ∈ (univ : Finset W.Block)) : l b ≤ (W.part b).tally WalkData.marks := by
    by_cases m : b ∈ W.leftBlocks
    · rw [left _ m]
      by_cases r : (W.part b).Meets true
      · exact (h b).shore ⟨W.in_left.mp m,r⟩ false
      have z := Nat.eq_zero_of_not_pos (mt ((h b).rim true).mpr r)
      have a := (h b).bound
      unfold bill at a
      omega
    have n := mt W.in_left.mpr m
    have e := (W.part b).pure_count (fun t => n t.1)
    have side := ((W.part b).split_cost (W.ordered_part b o) (sp.restrict b)).1
    simp only [l,if_neg m,if_pos (W.in_right.mpr n),e.2,(W.part b).no_ends n]
    omega
  rw [← total,W.tally_parts]
  refine ⟨sum_le_sum budget,fun eq b m => ?_⟩
  exact (left b m).symm.trans ((sum_eq_sum_iff_of_le budget).mp eq b (mem_univ b))

omit o sp h

theorem loop_cost (loop : W.Loop) : 0 < W.circuits := by
  by_cases z : W.oddCycles = 0
  · rw [circuits,if_pos ⟨W.odd_cycles_zero.mp z,loop⟩]
    omega
  unfold circuits
  omega

theorem cost_left {B : W.Block} (m : B ∈ W.leftBlocks) :
    (W.part B).circuits ≤ W.leftReserve :=
  single_le_sum (f := fun b => (W.part b).circuits) (fun _ _ => Nat.zero_le _) m

theorem loop_district {c} (cl : (W.record c).Closed)
    (m : W.district c ∈ W.leftBlocks) : 0 < W.leftReserve := by
  obtain ⟨⟨B,x⟩,rfl⟩ := W.partition.surjective c
  change (W.record (W.pieceClass B x)).Closed at cl
  change W.district (W.pieceClass B x) ∈ W.leftBlocks at m
  rw [W.record_piece] at cl
  rw [W.district_piece] at m
  exact ((W.part B).loop_cost ⟨x,cl⟩).trans_le (W.cost_left m)

def rightOdd := ∑ b ∈ W.rightOnly, (W.part b).oddCycles

theorem odd_reserve (small : W.leftReserve ≤ 1) :
    W.leftReserve + W.rightOdd = W.oddCycles := by
  have e (B) (m : B ∈ W.leftBlocks) : (W.part B).circuits = (W.part B).oddCycles := by
    have z := (W.cost_left m).trans small
    unfold circuits at *
    split at z
    · omega
    rw [if_neg ‹_›,add_zero]
  unfold leftReserve rightOdd rightOnly
  rw [sum_congr rfl e,add_comm,sum_sdiff (subset_univ W.leftBlocks),W.sum_odd_cycles]

theorem odd_bound : W.rightOdd ≤ ∑ b ∈ W.rightOnly, (W.part b).tally WalkData.marks := by
  apply sum_le_sum
  intro b _
  apply le_trans _ (W.part b).odd_le
  rw [odd_split]
  exact Nat.le_add_left _ _

include h in
theorem right_meets (exact' : W.TightRight) {B} (m : B ∈ W.rightOnly) :
    (W.part B).Meets true := by
  by_contra n
  have z := (h B).inside (W.in_right.mp m) n
  have p := exact' B m
  exact n (((h B).rim _).mpr (by omega))

include o sp

theorem right_end (tight : W.TightRight) {i} (m : W.block i ∈ W.rightOnly) :
    W.kind i = true ∧ (W.join (i,true) = (i,true) ↔ ¬W.join (i,false) = (i,false)) ∧
    (∀ t, W.join (i,t) ≠ (i,t) → W.mark (W.node (i,t))) := by
  let B := W.block i
  let j : W.Within B := ⟨i,rfl⟩
  obtain ⟨s,a,b⟩ := (W.part B).split_ends (W.ordered_part B o) (sp.restrict B)
    (W.in_right.mp m) (tight B m) j
  have e (t) : (W.part B).join (j,t) = (j,t) ↔ W.join (i,t) = (i,t) := by
    rw [← (W.include_inj B).eq_iff,W.include_link]
    rfl
  rw [e,e] at a
  refine ⟨s,a,fun t ne => ?_⟩
  have y := ((W.embedding B).mark _).mpr (b t (mt (e t).mp ne))
  cases t <;> exact y

end Wiring

end
end PolygonDissection.Research.RowGraph
