import PolygonDissection.Research.RowGraph.RimParity
import PolygonDissection.Research.RowGraph.Account

/-! # The sharp budget on the original pair of tilings

This step separates the two direction and area obligations from all
the incidence, order, mark and circuit arguments.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealAngleFiber LeafVDAngleBalance LeafRealPieces LeafVertexProjection
open LeafTreeSupport CornerDeletion
open scoped BigOperators
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
open Finset

/-- Some free endpoint lies over a component with positive cycle rank. -/
def Visible := ∃ a : D.Ports, ¬ D.disk (D.cluster (D.vertex a.val))

theorem visible_class (visible : D.Visible) : ∃ c : F, ¬ D.disk (D.tag p c) := by
  obtain ⟨a,notTree⟩ := visible
  obtain ⟨d,rfl⟩ := D.encode.surjective a
  exact ⟨(N).cut.cls d,notTree⟩

/-- When every original corner lies over a tree, visibility supplies
a closed circuit. If one has an odd mark count, at least two such
circuits lie over the very same cornerless component. No uniform
angle, length or row inequality is used. -/
theorem tree_alternative (visible : D.Visible) (tree : ∀ C, D.hit C → D.disk C) :
    (N).EvenCycles ∧ (N).Loop ∨ ∃ C, ¬D.hit C ∧ 2 ≤ D.oddLoops p C := by
  by_cases zero : (N).EvenCycles
  · obtain ⟨c,nd⟩ := D.visible_class p visible
    have h : ¬0 < D.r (D.tag p c) + D.sCount (D.tag p c) := fun t => nd (tree _ t)
    exact .inl ⟨zero,c,D.no_corners_closed p c (by omega) (by omega)⟩
  unfold Wiring.EvenCycles at zero
  push_neg at zero
  obtain ⟨c,hc,h⟩ := zero
  let C := D.tag p c
  have miss : ¬D.hit C := fun t => D.tree_open p c (tree _ t) hc
  have le : ((N).record c).odd ≤ D.returns p C :=
    in_fibre (D.tag p) (fun t => ((N).record t).odd) (x := c) rfl
  have par := (D.missed p miss).2.2
  refine .inr ⟨C,miss,?_⟩
  have eq : D.oddLoops p C = D.returns p C := by
    refine sum_congr rfl fun d hd => if_pos ?_
    simp only [Finset.mem_filter] at hd
    have e : D.tag p d = C := hd.2
    unfold hit at miss
    apply D.no_corners_closed p d <;> rw [e] <;> omega
  omega

variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)
variable (pay : Wiring.Pays (D.wiring p))
include pay

/-- If all original corners are on trees, visibility supplies a closed
circuit. Either a missed component has two odd circuits, or the row
inequality itself has two units to spare. -/
theorem all_on_trees (visible : D.Visible) (tree : ∀ C, D.hit C → D.disk C) :
    2 ≤ D.residue p ∨ ∃ C, ¬D.hit C ∧ 2 ≤ D.returns p C := by
  rcases D.tree_alternative p visible tree with ⟨even,c,hc⟩|⟨C,miss,two⟩
  · exact .inl (D.residue_closed p pay even c hc)
  exact .inr ⟨C,miss,two.trans (D.oddLoops_le p C)⟩

include a b
theorem combine (visible : D.Visible) :
    (m : ℤ) + n + 6 - W m n ≤ 4 * Fintype.card K := by
  obtain ⟨x,y,hx,hy,total,slack⟩ := coefficients m n
  let loss (C : D.Cluster) := (D.summary p C).defect m n x y
  have local' (C) := D.component_lower p a b hx hy total C
  have le (C) (_ : C ∈ (univ : Finset D.Cluster)) : D.floor C ≤ loss C := (local' C).1
  have nn (C) (hc : C ∈ (univ : Finset D.Cluster)) := (D.floor_nonneg C).trans (le C hc)
  have rows := D.residue_nonneg p pay
  have v := sum_le_sum le
  have r : (0 : ℝ) ≤ D.residue p := by exact_mod_cast rows
  let gap := 4 * (Fintype.card K : ℤ) - m - n - 4 + W m n
  have eq : ∑ C, loss C + D.residue p = (gap : ℝ) := D.decomposition p a b total
  by_contra! small
  have cap : (gap : ℝ) ≤ 1 := by exact_mod_cast (show gap ≤ 1 by unfold gap; omega)
  by_cases trees : ∀ C, D.hit C → D.disk C
  · rcases D.all_on_trees p pay visible trees with two|⟨C,miss,two⟩
    · have h : (2 : ℝ) ≤ D.residue p := by exact_mod_cast two
      linarith [sum_nonneg nn]
    have h : (2 : ℝ) ≤ D.returns p C := by exact_mod_cast two
    have lo : (D.returns p C : ℝ) ≤ loss C := D.missed_bound p miss
    linarith [single_le_sum nn (mem_univ C)]
  push_neg at trees
  obtain ⟨C,hit,nd⟩ := trees
  have lower : 1 ≤ ∑ i, D.floor i := by
    have l := single_le_sum (f := D.floor) (fun i _ => D.floor_nonneg i) (mem_univ C)
    rwa [floor,if_pos ⟨hit,nd⟩] at l
  have one : gap = 1 := by exact_mod_cast (show (gap : ℝ) = 1 by linarith)
  have sat := (sum_eq_sum_iff_of_le le).mp (by linarith)
  have w := ((local' C).2 (sat C (mem_univ C))).1 hit nd
  obtain ⟨odd,strict⟩ := odd_budget a.size b.size w one
  obtain ⟨sx,sy⟩ := slack strict
  have tight : D.residue p = 0 := by exact_mod_cast (show (D.residue p : ℝ) = 0 by linarith)
  apply odd
  rw [← D.left_size a]
  exact D.saturated_even p pay tight (fun i => ((local' i).2 (sat i (mem_univ i))).2 sx sy)

omit a b pay

theorem regular_bound {M : ℝ} (A : Regular H m L) (B : Regular G n M)
    (irr : Irrational (M / L)) (visible : D.Visible) :
    (m : ℤ) + n + 6 - W m n ≤ 4 * Fintype.card K :=
  D.combine A.pos A.toEquiangular B.toEquiangular
    ((D.wiring A.pos).pays (D.wiring_ordered A.toEquilateral B.toEquilateral) irr) visible

end Diagram

end
end PolygonDissection.Research.RowGraph
