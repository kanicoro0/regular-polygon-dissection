import PolygonDissection.Research.RowGraph.ClusterPaths
import PolygonDissection.Research.RowGraph.Region

/-! # Component budgets in a dissection

Keep all vertex components. Count an odd closed path just like an odd
return for the cost, while keeping it separate in the region record.
Even closed paths are handled globally, since a row component with no
rim has its own Euler estimate.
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

def oddLoops (C : D.Cluster) :=
  D.atCluster p C (fun z => if z.Closed then z.odd else 0)

theorem oddLoops_le (C : D.Cluster) : D.oddLoops p C ≤ D.returns p C := by
  apply sum_le_sum
  intro x _
  dsimp only
  split <;> omega

def due (C : D.Cluster) := D.crossing p C / 2 + D.returns p C

/-- Only the odd closed circuits are kept in this lower estimate. -/
def summary (C : D.Cluster) : Region where
  r := D.r C
  s := D.sCount C
  χ := chi D.source C.val
  e := D.eCount C
  x := D.crossing p C / 2
  y := D.returns p C - D.oddLoops p C
  c := D.oddLoops p C
  o := D.oddLoops p C

theorem cost_eq (C : D.Cluster) : (D.summary p C).cost = D.due p C := by
  have h := D.oddLoops_le p C
  simp only [summary,Traffic.cost,due]
  omega

theorem sum_due : 2 * ∑ C, D.due p C = (N).tally WalkData.charge := by
  rw [← D.sum_clusters,mul_sum]
  apply sum_congr rfl
  intro C _
  have h : D.atCluster p C WalkData.charge = D.crossing p C + 2 * D.returns p C := by
    simp only [atCluster,crossing,returns,fibre,WalkData.charge,sum_add_distrib,mul_sum]
  rw [h,due]
  have := D.crossing_even p C
  omega

variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)
include a b

theorem component_angle (C : D.Cluster) :
    ∃ z : ℤ, 2 * (D.r C / (m : ℝ)) - 2 * (D.sCount C / (n : ℝ)) = z ∧
      ((D.r C : ℤ) - D.sCount C - z - D.eCount C) % 2 = 0 :=
  D.bipartite.region_angle (D.left_turn a) (D.right_turn b) C.val (D.cluster_closed C) _ rfl

theorem regular_units (C : D.Cluster) (d l r : ℤ)
    (left : (d : ℝ) * (1 - 2 / (m : ℝ)) = l)
    (right : (d : ℝ) * (1 - 2 / (n : ℝ)) = r) :
    ∃ t : ℤ, (D.r C : ℤ)*l - D.sCount C*r = d*(D.eCount C + 2*t) :=
  D.component_units C d l r
    (fun x h => by rw [D.left_turn a x (mem_inter.mp h).2]; exact left)
    (fun x h => by rw [D.right_turn b x (mem_inter.mp h).2]; exact right)

theorem valid {C : D.Cluster} (hit : D.hit C) : (D.summary p C).Valid m n := by
  have even := D.crossing_even p C
  have le := D.oddLoops_le p C
  constructor
  · exact D.component_angle a b C
  · simp only [summary]
    intro zero
    rw [D.marks_parity p C (by omega)]
    omega
  · exact le_rfl
  · exact D.chi_le C
  · exact D.disk_corners C
  · simp only [summary]
    intro disk r s
    have h := D.tree_two_crossings p (C := C) disk r s
    omega
  · simp only [summary]
    exact fun h => D.cross_corners p (C := C) (by omega)
  · simp only [summary]
    unfold Diagram.hit at hit
    omega

omit a b in
/-- Without a host corner, the ordinary angle budget makes the
number of marks even. Every path there is closed. -/
theorem missed {C : D.Cluster} (miss : ¬ D.hit C) :
    chi D.source C.val ≤ 0 ∧ D.crossing p C = 0 ∧ D.returns p C % 2 = 0 := by
  have zero := D.chi_le C
  have nd : ¬ D.disk C := fun h => miss (D.disk_corners C h)
  have c0 : D.crossing p C = 0 := Nat.eq_zero_of_not_pos (fun e =>
    miss (Nat.add_pos_left (D.cross_corners p e).1 _))
  unfold disk at nd
  refine ⟨by omega,c0,?_⟩
  unfold hit at miss
  have r0 : D.r C = 0 := by omega
  have s0 : D.sCount C = 0 := by omega
  obtain ⟨_,par⟩ := D.component_units C 1 0 0
    (by rw [card_eq_zero.mp r0]; simp)
    (by rw [card_eq_zero.mp s0]; simp)
  have := D.marks_parity p C c0
  omega

def floor (C : D.Cluster) : ℝ := if D.hit C ∧ ¬D.disk C then 1 else 0

omit a b in
theorem floor_nonneg (C : D.Cluster) : 0 ≤ D.floor C := by
  unfold floor
  split <;> norm_num

variable {x y : ℝ} (hx : (A m : ℝ) ≤ x) (hy : (A n : ℝ) ≤ y) (total : x + y = W m n)

omit a b in
theorem missed_bound {C : D.Cluster} (miss : ¬ D.hit C) :
    (D.returns p C : ℝ) ≤ (D.summary p C).defect m n x y := by
  obtain ⟨hz,cr,_⟩ := D.missed p miss
  have hn : (chi D.source C.val : ℝ) ≤ 0 := by exact_mod_cast hz
  unfold hit at miss
  rw [Region.defect,D.cost_eq]
  simp only [Region.weight,summary,due,cr,show D.r C = 0 by omega,show D.sCount C = 0 by omega]
  push_cast
  simp only [zero_div,mul_zero]
  linarith

include hx hy total in
theorem component_lower (C : D.Cluster) :
    D.floor C ≤ (D.summary p C).defect m n x y ∧
    (D.floor C = (D.summary p C).defect m n x y →
      (D.hit C → ¬ D.disk C → W m n = m.gcd n) ∧
      ((A m : ℝ) < x → (A n : ℝ) < y → D.returns p C = 0)) := by
  by_cases hc : D.hit C
  · have hr : D.r C ≤ m := (Finset.card_le_card Finset.inter_subset_right).trans_eq (D.left_size a)
    have hs : D.sCount C ≤ n := (Finset.card_le_card Finset.inter_subset_right).trans_eq (D.right_size b)
    have s := (D.summary p C).local_bound (D.valid p a b hc) a.size b.size hr hs hx hy total
    have eq : D.floor C = (D.summary p C).base := by
      simp only [floor,hc,true_and,disk,Region.base,summary,ite_not]
    rw [eq]
    refine ⟨s.1,fun e => ⟨fun _ => (s.2 e).1,fun u v => ?_⟩⟩
    have h := (s.2 e).2 u v
    simp only [summary] at h
    omega
  have lo := D.missed_bound p (m := m) (n := n) (x := x) (y := y) hc
  rw [floor,if_neg (fun h => hc h.1)]
  refine ⟨le_trans (by positivity) lo,fun eq => ⟨fun hit => (hc hit).elim,fun _ _ => ?_⟩⟩
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast lo.trans_eq eq.symm)

end Diagram

end
end PolygonDissection.Research.RowGraph
