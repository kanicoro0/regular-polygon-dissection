import PolygonDissection.Research.RowGraph.SquareBudget

/-! # A sharp count of square pairs by tree shortage and odd square returns -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable (a : Equiangular H 4) (b : Equiangular G 6) (three : Fintype.card K = 3)

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))

/-- The loss of one tree per pair or triple of original corners. -/
def shortage (C : D.Cluster) :=
  ((D.squarePairs C : ℤ) + D.hexTriples C - chi D.source C.val).toNat

def shortfall := ∑ C, D.shortage C

theorem shortage_le (C) : D.shortage C ≤ D.shortfall :=
  single_le_sum (f := D.shortage) (fun _ _ => Nat.zero_le _) (mem_univ _)

include a b

theorem shortage_eq (C) :
    (D.shortage C : ℤ) = D.squarePairs C + (D.hexTriples C : ℤ) - chi D.source C.val := by
  have h := D.chi_le C
  have q := D.units46 a b C
  have t := D.disk_corners C
  unfold disk at t
  unfold shortage
  omega

include three

theorem shortfall_eq : 2 * D.shortfall + D.marks.card = 6 := by
  have h : (D.shortfall : ℤ) = 4 - euler D.V D.E := by
    rw [shortfall,Nat.cast_sum]
    simp only [D.shortage_eq a b,sum_sub_distrib,sum_add_distrib,← Nat.cast_sum,
      D.pair_count a b,D.triple_count a b,D.sum_chi]
    norm_num
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b,three] at e
  omega

theorem pairs_bound (C) : D.squarePairs C ≤ D.shortage C + D.squareEnds p C := by
  have q := D.shortage_eq a b C
  have l := D.chi_le C
  by_cases hi : 0 < D.hexTriples C
  · omega
  by_cases tr : D.disk C
  · have u := D.units46 a b C
    have z : D.sCount C = 0 := by omega
    have := D.square_tree p tr a z three.le
    omega
  unfold disk at tr
  omega

theorem pairs_total : 2 ≤ D.shortfall + (N).oddEnds false := by
  have e := sum_le_sum (s := univ) (fun C _ => D.pairs_bound a b three p C)
  rwa [sum_add_distrib,D.pair_count a b,D.sum_square_ends] at e

theorem pairs_exact (eq : D.shortfall + (N).oddEnds false = 2) (C) :
    D.squarePairs C = D.shortage C + D.squareEnds p C := by
  have e : ∑ C, D.squarePairs C = ∑ C, (D.shortage C + D.squareEnds p C) := by
    rw [sum_add_distrib,D.pair_count a b,D.sum_square_ends]
    exact eq.symm
  exact (sum_eq_sum_iff_of_le (fun B _ => D.pairs_bound a b three p B)).mp e C (mem_univ _)

theorem triples_exact (eq : D.shortfall + (N).oddEnds false = 2)
    (C) (t : 0 < D.sCount C) : D.disk C ∧ D.sCount C = 3 := by
  have v := D.pairs_exact a b three p eq C
  have u := D.units46 a b C
  have i := D.shortage_eq a b C
  have j := D.chi_le C
  unfold disk
  omega

theorem single_pair (bound : D.shortfall ≤ 1) (C) : D.squarePairs C ≤ 1 := by
  have k := D.shortage_le C
  have i := D.shortage_eq a b C
  have j := D.chi_le C
  have z := D.units46 a b C
  have g := D.square_path (B := C) (a := a) (cap := three.le)
  unfold disk at g
  omega

theorem pure_pairs (bound : D.shortfall ≤ 1) (pure : D.separate) :
    2 ≤ (N).oddEnds false + (N).oddCycles := by
  have le (C) (_ : C ∈ (univ : Finset D.Cluster)) :
      D.squarePairs C ≤ D.squareEnds p C + D.oddLoops p C := by
    have lo := D.single_pair a b three bound C
    by_cases one : D.squarePairs C = 1
    · have l := D.units46 a b C
      have r : 0 < D.r C := by omega
      have s := Nat.eq_zero_of_not_pos (fun t => pure C ⟨r,t⟩)
      exact one.trans_le (D.odd_of_pair p a C s one)
    omega
  have z := sum_le_sum le
  rwa [sum_add_distrib,D.sum_square_ends,D.sum_loops,D.pair_count a b] at z

omit three in
theorem mix_disk (bound : D.shortfall ≤ 1) (C) (mix : D.mixed C) :
    D.disk C ∧ ∀ B, D.hit B → D.disk B := by
  have u := D.units46 a b C
  have e := D.shortage_eq a b C
  have le := D.shortage_le C
  have hi := D.chi_le C
  unfold mixed at mix
  have t : D.disk C := by unfold disk;omega
  refine ⟨t,fun B hit => ?_⟩
  by_cases n : B = C
  · rwa [n]
  have total : D.shortage B + D.shortage C ≤ D.shortfall := by
    rw [← sum_pair n]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have i := D.shortage_eq a b B
  have g := D.units46 a b B
  have j := D.chi_le B
  unfold Diagram.hit at hit
  unfold disk
  omega

/-- A two-mark mixed block has crossing paths but no odd returns.
At equality the only possible non-tree containing a corner would
have to contain all four square corners. -/
theorem small_contradiction (vis : D.Visible) (two : D.marks.card = 2)
    (cross : 0 < (N).crossings) (odd : (N).tally WalkData.odd = 0) (z : (N).reserve = 0) :
    False := by
  have no := (N).odd_split
  have s := D.shortfall_eq a b three
  have eq : D.shortfall + (N).oddEnds false = 2 := by omega
  obtain ⟨C,mix⟩ := D.meets_both p cross
  have all (B) (hit : D.hit B) : D.disk B := by
    by_cases t : 0 < D.sCount B
    · exact (D.triples_exact a b three p eq B t).1
    have h : B ≠ C := fun e => t (e.symm ▸ mix.2)
    have total : D.squarePairs B + D.squarePairs C ≤ 2 := by
      rw [← D.pair_count a b,← sum_pair h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have g := D.units46 a b C
    have j := D.units46 a b B
    unfold mixed at mix
    unfold Diagram.hit at hit
    have r := D.odd_of_pair p a B (by omega) (by omega)
    have y : D.squareEnds p B ≤ (N).oddEnds false :=
      (single_le_sum (f := D.squareEnds p) (fun _ _ => Nat.zero_le _) (mem_univ B)).trans_eq
        (D.sum_square_ends p)
    have o : D.oddLoops p B ≤ (N).oddCycles :=
      (single_le_sum (f := D.oddLoops p) (fun _ _ => Nat.zero_le _) (mem_univ B)).trans_eq
        (D.sum_loops p)
    omega
  have := D.tree_circuits p vis all
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
