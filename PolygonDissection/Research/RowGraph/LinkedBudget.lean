import PolygonDissection.Research.RowGraph.CornerUnits

/-! # Matching the two budgets in the communicating case -/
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

include a b

theorem even_rims (k) : 2 ∣ (N).sides k := by
  rw [Wiring.sides,D.tally_visits]
  cases k
  · change 2 ∣ 2 * D.leftSet.card / 2
    rw [D.left_size a]
    decide
  change 2 ∣ 2 * D.rightSet.card / 2
  rw [D.right_size b]
  decide

variable (vis : D.Visible) (bounds : ∀ j, ((D.wiring p).part j).Bounds)
    (mix : ¬ (D.wiring p).Separated)
include vis bounds three mix

theorem linked_lower : D.shortfall ≤ 1 := by
  by_contra! big
  have h := D.shortfall_eq a b three
  have low : (N).tally WalkData.marks ≤ 2 := by rw [D.tally_marks];omega
  obtain ⟨q,x,o,r⟩ := (N).small_total bounds mix (D.even_rims a b p) low
  rw [D.tally_marks] at q
  exact D.small_contradiction a b three p vis q x o r

theorem linked_budget :
    (N).total = (N).tally WalkData.marks ∧ (N).oddEnds true = 0 ∧
    (N).crossings + (N).taxes = 1 ∧ (N).reserve ≤ 2 ∧
    (0 < (N).oddCycles → D.shortfall + (N).oddEnds false = 2) := by
  have low := D.linked_lower a b three p vis bounds mix
  have e := D.shortfall_eq a b three
  have i := (N).total_mix bounds mix
  have c := (N).cycle_reserve
  have cost := (N).total_le bounds
  have pay := D.pairs_total a b three p
  rw [D.tally_marks] at cost ⊢
  unfold Wiring.total at cost ⊢
  by_cases pure : D.separate
  · have x := (N).crossings_zero (D.no_crossing p pure)
    have need := D.pure_pairs a b three p low pure
    by_cases full : D.marks.card = 6
    · have t := D.tree_circuits p vis (fun C =>
        (D.loaded a b (.inr rfl) three full C).2.1.mp)
      omega
    omega
  unfold separate at pure
  push_neg at pure
  obtain ⟨C,g⟩ := pure
  have disk := D.mix_disk a b low C g
  have t := D.tree_circuits p vis disk.2
  have two := D.tree_two_crossings p disk.1 g.1 g.2
  have v : D.crossing p C ≤ 2 * (N).crossings := by
    rw [← D.mixed_cross p]
    exact single_le_sum (f := D.crossing p) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have u := D.shortage_eq a b C
  have w := D.units46 a b C
  have k := D.shortage_le C
  have l := D.chi_le C
  unfold mixed at g
  omega

theorem linked_shape :
    (∀ C, 0 < D.sCount C → D.disk C ∧ D.sCount C = 3) ∧
    (∀ j, ((N).part j).Meets false ∨ ((N).part j).Meets true) ∧
    0 < (N).oddCycles ∧
    ∃ j k, j ≠ k ∧ ((N).part j).Both ∧ ¬ ((N).part k).Meets false ∧
      ((N).part j).sides true = 1 ∧
      ((N).part k).sides true = 1 ∧
      ∀ t, t ≠ j → t ≠ k → ((N).part t).Meets true → ((N).part t).tally WalkData.marks = 0 := by
  obtain ⟨j,m⟩ := not_forall.mp mix
  obtain ⟨eq,y,u,v,c⟩ := D.linked_budget a b three p vis bounds mix
  obtain ⟨l,out,g,k,n,pure,r,z⟩ := (N).right_blocks bounds eq y u v (D.even_rims a b p true) j (not_not.mp m)
  exact ⟨D.triples_exact a b three p (c g),out,g,j,k,n.symm,not_not.mp m,pure,l,r,z⟩

end
end PolygonDissection.Research.RowGraph.Diagram
