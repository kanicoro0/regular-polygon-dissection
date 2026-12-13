import PolygonDissection.Research.RowGraph.SameGap

/-! # Concentration of the crossing paths in a single block -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- If a fibre uses every crossing, its first-rim visits dominate
the crossing count. Equality identifies membership at every such
visit. This applies to row blocks and vertex components alike. -/
theorem crossing_fibre {Z : Type*} (f : W.cut.Class → Z) (z : Z)
    (all : fibre f (fun i => (W.record i).crosses) z = W.tally WalkData.crosses) :
    W.tally WalkData.crosses ≤ fibre f (fun i => (W.record i).visits false) z ∧
    (W.tally WalkData.crosses = fibre f (fun i => (W.record i).visits false) z →
      ∀ i, 0 < (W.record i).visits false → (f i = z ↔ (W.record i).Mixed)) := by
  have cr (i) (_ : i ∈ univ) : (if f i = z then (W.record i).crosses else 0) ≤
      (W.record i).crosses := by split <;> omega
  have le (i) (_ : i ∈ univ) : (if f i = z then (W.record i).crosses else 0) ≤
      (if f i = z then (W.record i).visits false else 0) := by
    unfold WalkData.crosses WalkData.Mixed
    split_ifs <;> omega
  unfold fibre at *
  rw [sum_filter] at all
  rw [sum_filter,← all]
  refine ⟨sum_le_sum le,fun e i v => ?_⟩
  have k := (sum_eq_sum_iff_of_le le).mp e _ (mem_univ i)
  have q := (sum_eq_sum_iff_of_le cr).mp all _ (mem_univ i)
  rw [q] at k
  unfold WalkData.crosses at k
  split_ifs at k <;> first | tauto | omega

theorem district_sum (B : W.Block) (v) :
    fibre W.district (fun i => v (W.record i)) B = (W.part B).tally v := by
  symm
  apply sum_bij (fun i _ => W.pieceClass B i)
  · intro i _
    simp only [mem_filter,mem_univ,W.district_piece,and_self]
  · exact fun _ _ _ _ e => W.class_inj _ e
  · intro y m
    obtain ⟨⟨i,j⟩,rfl⟩ := W.partition.surjective y
    simp only [mem_filter,mem_univ,true_and] at m
    have e := (W.district_piece i j).symm.trans m
    subst i
    exact ⟨_,mem_univ j,rfl⟩
  exact fun i _ => congrArg v (W.record_piece _ _).symm

variable (bounds : ∀ j, (W.part j).Bounds)
include bounds

variable {α : ℝ} (o : W.Ordered α) (irr : Irrational α)
    (ret : W.SelfReturns true) (paid : ∀ j ∈ W.leftBlocks, (W.part j).OneSided)
include o irr ret paid

theorem left_returns {j} (m : j ∈ W.leftBlocks) : (W.part j).ReturnBounds := by
  by_cases h : (W.part j).Meets true
  · exact W.return_bounds o irr ret ⟨W.in_left.mp m,h⟩ (paid j m)
  have n := (W.part j).pure_count (fun t => h t.2)
  exact ⟨(Nat.eq_zero_of_not_pos (mt ((bounds j).rim true).mpr h)).trans_le (Nat.zero_le _),
    fun e => by omega,fun e => by omega⟩

theorem return_cost :
    ∑ j ∈ W.leftBlocks, (W.part j).sides true ≤ W.crossings + W.taxes := by
  rw [← W.sum_mix bounds]
  exact (sum_le_sum (fun _ m => (W.left_returns bounds o irr ret paid m).cost)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

/-- Two crossings cannot be split between blocks if only one
odd closed circuit is affordable. With at most one odd return,
the two crossings then occupy exactly two first-rim sides. -/
theorem double_cross (x : W.crossings = 2) (c : W.leftReserve ≤ 1)
    (odd : W.oddEnds false ≤ 1) :
    ∃ B, ∀ d, 0 < (W.record d).visits false → (W.district d = B ↔ (W.record d).Mixed) := by
  have eq := (W.sum_crossings bounds).trans x
  have le (j) : (W.part j).crossings ≤ 2 := (single_le_sum (f := fun j => (W.part j).crossings)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq eq
  obtain ⟨B,m,two⟩ : ∃ j ∈ W.leftBlocks, (W.part j).crossings = 2 := by
    by_contra! n
    have side (j) (_ : j ∈ univ) : (W.part j).crossings ≤
        if j ∈ W.leftBlocks then (W.part j).circuits else 0 := by
      split
      · next m =>
        have unit := (W.left_returns bounds o irr ret paid m).single
        have := n j m
        specialize le j
        omega
      · next m =>
        exact ((W.part j).pure_count (fun t => m (W.in_left.mpr t.1))).1.le
    have q := sum_le_sum side
    rw [eq,← sum_filter,filter_mem_eq_inter,univ_inter] at q
    exact Nat.not_succ_le_self _ (q.trans c)
  obtain ⟨s,ev⟩ := (W.left_returns bounds o irr ret paid m).twice two
  have y := (single_le_sum (f := fun j => (W.part j).oddEnds false)
    (fun _ _ => Nat.zero_le _) (mem_univ B)).trans ((W.sum_odd_ends false).trans_le odd)
  have f : (W.part B).sides false = 2 := by omega
  have total := W.twice_cross bounds
  refine ⟨B,(W.crossing_fibre W.district B ?_).2 ?_⟩
  · rw [W.district_sum,(bounds B).cross,total,x,two]
  · rw [W.district_sum B (fun d => d.visits false),(bounds B).ends,total,x,f]

end Wiring

end
end PolygonDissection.Research.RowGraph
