import PolygonDissection.Research.RowGraph.TriangleMix

/-! # The two budgets force equality on every row meeting the square -/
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


variable (a : Equiangular H 4) (b : Equiangular G 3) (three : Fintype.card K = 3)
    {U : D.Cluster} (tri : D.sCount U = 3)

local notation "R" => Side D.s
local notation "V" => D.branches U
variable (split : ∀ s : Side D.s, s ∈ splitSides D.s D.hs)

variable {α : ℝ} (o : (D.wiring p).Ordered α) (bounds : ∀ b, ((D.wiring p).part b).Bounds)

include b in
theorem triangle_sides : (N).sides true = 3 := by
  rw [Wiring.sides,D.tally_visits]
  change 2 * D.rightSet.card / 2 = 3
  rw [D.right_size b]

include a b tri three split o bounds

theorem triangle_tight :
    (N).TightRight ∧ D.disk U ∧ (∀ C, ¬D.disk C → chi D.source C.val = 0) ∧
    (N).oddEnds false + (N).leftReserve + (N).taxes ≤ 2 * (V).card ∧
    ((N).oddEnds false + (N).leftReserve + (N).taxes = 2 * (V).card →
      ∀ B ∈ (N).leftBlocks, ((N).part B).OneSided) := by
  have sp := D.split_right p split
  obtain ⟨par,up,all⟩ := D.branch_marks a b three U
  have v := (D.branch_size a b tri).1
  have y := D.branch_bound p a b three tri
  have z := (N).even_excess bounds
  obtain ⟨lo,eq⟩ := (N).left_account o sp bounds
  rw [Wiring.paysLeft,D.triangle_sides p b,D.tally_marks] at lo eq
  have many (two : (V).card = 2) : 1 ≤ (N).taxes := by
    have n : ¬ (N).Separated := fun s => by
      have := D.separated_branch p a b three tri split s
      omega
    have m := (N).total_mix bounds n
    have x := (D.triangle_crossings p b tri).1
    have e := (D.triangle_cluster a b).2 U
    omega
  have zero : (N).rightExcess = 0 := by omega
  obtain ⟨t,j⟩ := all (by omega)
  exact ⟨(N).exact_right o sp zero,t,j,by omega,fun e => eq (by omega)⟩

/-- Necessary equalities in the two simultaneous partitions of the
same ports. They are consequences of the dissection, including
visibility, and are not part of the input to the final theorem. -/
structure TriangleEquality (T : D.Cluster) : Prop where
  tree : D.disk T
  right : (D.wiring p).TightRight
  mix : ¬(D.wiring p).Separated
  price : (D.wiring p).taxes + D.squarePairs T = 1
  circuits : (D.wiring p).leftReserve ≤ 1
  paid : ∀ B ∈ (D.wiring p).leftBlocks, ((D.wiring p).part B).OneSided
  odd : (D.wiring p).rightOdd % 2 = 1
  returns : (D.wiring p).oddEnds false + D.squarePairs T = (D.wiring p).leftReserve + 1

theorem triangle_equality (vis : D.Visible) : D.TriangleEquality p U := by
  obtain ⟨tight,tr,rank,cost,eq⟩ := D.triangle_tight p a b three tri split o bounds
  have mix := D.triangle_mixes p b tri split o tight tr
  have m := (N).total_mix bounds mix
  have x := (D.triangle_crossings p b tri).1
  have u := (D.triangle_cluster a b).2 U
  obtain ⟨le,full⟩ := D.branch_size a b tri
  have y := D.branch_bound p a b three tri
  have c (e : (V).card + D.squarePairs U = 2) : 0 < (N).leftReserve :=
    D.left_loop p split o tight b vis (fun C nd => by
      have ne : C ≠ U := fun l => nd (l.symm ▸ tr)
      exact ⟨full e C ne nd,D.off_triangle b tri ne,rank C nd⟩)
  have paid := eq (by omega)
  have small : (N).leftReserve ≤ 1 := by omega
  have par := D.branch_parity p a b tri tr (by omega)
  have odd := (N).odd_reserve small
  exact ⟨tr,tight,mix,by omega,small,paid,by omega,by omega⟩

end
end PolygonDissection.Research.RowGraph.Diagram
