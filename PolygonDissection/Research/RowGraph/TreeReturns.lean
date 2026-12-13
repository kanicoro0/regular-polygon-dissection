import PolygonDissection.Research.RowGraph.Conditional
import PolygonDissection.Research.RowGraph.PureTrees
import PolygonDissection.Research.RowGraph.RightBlocks

/-! # Odd returns and visibility over the vertex components -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))

def squarePairs (C : D.Cluster) := D.r C / 2

theorem sum_square_pairs (sq : Equiangular H 4) (pairs : ∀ C, D.r C = 2 * D.squarePairs C) :
    ∑ C, D.squarePairs C = 2 := by
  have s : (∑ C, D.r C) = 4 := (D.sum_card _).trans (D.left_size sq)
  simp_rw [pairs,← mul_sum] at s
  omega

def squareEnds (C : D.Cluster) := D.atCluster p C (fun d => if 0 < d.visits false then d.odd else 0)

theorem sum_square_ends : ∑ C, D.squareEnds p C = (N).oddEnds false :=
  D.sum_clusters _ _

theorem sum_loops : ∑ C, D.oddLoops p C = (N).oddCycles :=
  D.sum_clusters _ _

theorem pure_returns (C) (s : D.sCount C = 0) :
    D.returns p C = D.squareEnds p C + D.oddLoops p C := by
  unfold returns squareEnds oddLoops atCluster fibre
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c m
  simp only [mem_filter,mem_univ,true_and] at m
  have off : ((N).record c).visits true = 0 := Nat.eq_zero_of_not_pos fun t =>
    Nat.ne_of_gt ((D.visits_right p C).mp ⟨_,m,t⟩) s
  simp only [WalkData.Closed,off,and_true]
  split_ifs <;> omega

theorem disk_no_loops {C} (tr : D.disk C) : D.oddLoops p C = 0 := by
  apply sum_eq_zero
  intro c m
  simp only [mem_filter,mem_univ,true_and] at m
  have t : D.disk (D.tag p c) := by rw [m]; exact tr
  exact if_neg (D.tree_open p c t)

theorem mixed_cross : (∑ C, D.crossing p C) = 2 * (N).crossings := by
  have h (C) (_ : C ∈ (univ : Finset D.Cluster)) : 2 ∣ D.crossing p C :=
    Nat.dvd_of_mod_eq_zero (D.crossing_even p C)
  rw [Wiring.crossings,← D.sum_clusters]
  change _ = 2 * ((∑ C, D.crossing p C) / 2)
  have e := dvd_sum h
  omega

theorem meets_both (x : 0 < (N).crossings) : ∃ C, D.mixed C := by
  by_contra! n
  have no (C) (_ : C ∈ (univ : Finset D.Cluster)) : D.crossing p C = 0 :=
    Nat.eq_zero_of_not_pos (fun h => n C (D.cross_corners p h))
  have := D.mixed_cross p
  rw [sum_eq_zero no] at this
  omega

/-- Closed circuits contribute at least two when every host
corner belongs to a tree. -/
theorem tree_circuits (vis : D.Visible) (tr : ∀ C, D.hit C → D.disk C) :
    2 ≤ (N).reserve := by
  rcases D.tree_alternative p vis tr with ⟨even,loop⟩|⟨C,_,two⟩
  · exact (N).even_reserve even loop
  apply le_trans _ (N).cycle_reserve
  rw [← D.sum_loops]
  exact two.trans (single_le_sum (f := D.oddLoops p) (fun _ _ => Nat.zero_le _) (mem_univ C))

/-- If a component meets only the square, its number of odd
returns (including closed paths) has the parity of the number
of corner pairs. No tree or owner-count assumption is needed. -/
theorem square_parity (sq : Equiangular H 4)
    (C) (s : D.sCount C = 0) :
    D.r C = 2 * D.squarePairs C ∧
    (D.squareEnds p C + D.oddLoops p C) % 2 = D.squarePairs C % 2 := by
  have n : D.crossing p C = 0 := Nat.eq_zero_of_not_pos
    (fun pos => Nat.ne_of_gt (D.cross_corners p pos).2 s)
  have e := D.marks_parity p C n
  rw [D.pure_returns p C s] at e
  obtain ⟨_,h⟩ := D.component_units C 2 1 0
    (by intro x hx; rw [D.left_turn sq x (mem_inter.mp hx).2]; norm_num)
    (by rw [card_eq_zero.mp s]; simp)
  unfold squarePairs
  omega

/-- A single pair of square corners forces an odd return or an odd
closed circuit in its vertex component. -/
theorem odd_of_pair (sq : Equiangular H 4) (C) (s : D.sCount C = 0)
    (one : D.squarePairs C = 1) : 1 ≤ D.squareEnds p C + D.oddLoops p C := by
  have := (D.square_parity p sq C s).2
  omega

/-- In a tree, the odd contribution has to come from an open path. -/
theorem square_tree {C} (tr : D.disk C) (sq : Equiangular H 4)
    (s : D.sCount C = 0) (cap : Fintype.card K ≤ 3) :
    D.r C = 2 ∧ 1 ≤ D.squareEnds p C := by
  have r := D.square_path tr sq s cap
  have h := D.odd_of_pair p sq C s (by rw [squarePairs,r])
  rw [D.disk_no_loops p tr,add_zero] at h
  exact ⟨r,h⟩

end
end PolygonDissection.Research.RowGraph.Diagram
