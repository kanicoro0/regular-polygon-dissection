import PolygonDissection.Research.RowGraph.BoundaryTransfer
import PolygonDissection.Research.RowGraph.HostArea
import PolygonDissection.Research.RowGraph.TreeLattice
import PolygonDissection.TargetScaleFunctional

/-! # Tree angles, scale separation and visibility

Restrict the genuine incidence diagram to a component, then use the
existing general tree cut theorem. All angles in the component are
controlled by the host turns and the straight angle. Neither a bound
on the number of pieces nor placement of an origin is needed.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


open LeafComponentBalance LeafVDComponent LeafComponentRestriction
open Aligned

theorem tree_subgroup {V E : Type*} [Fintype V] [Fintype E]
    (u v : E → V) (w : E → ℝ) (G : AddSubgroup ℝ)
    (hd : ∀ x, demand u v w x ∈ G)
    (e : E) (tree : rank u v (u e) = 0) : w e ∈ G :=
  tree_subgroup_on u v w G e tree (fun x _ => hd x)

/-- The target-scale functional is normalized at the actual lengths.
In particular we do not rescale the tilings. -/
theorem separate_lengths (A : Subfield ℝ) {L M : ℝ} (pos : 0 < L) (out : M / L ∉ A) :
    ∃ l : ℝ →ₗ[A] ℝ, l L = 0 ∧ l M = 1 := by
  obtain ⟨f,h,k⟩ := RationalAngleScales.target_functional A (M / L) out
  let l : ℝ →ₗ[A] ℝ :=
    { toFun := fun x => ↑(f (x/L))
      map_add' := fun x y => by rw [add_div,map_add,Subfield.coe_add]
      map_smul' := fun c x => by
        change (↑(f (((c : ℝ) * x)/L)) : ℝ) = (c:ℝ) * ↑(f (x/L))
        rw [mul_div_assoc]
        change (↑(f (c • (x/L))) : ℝ) = _
        rw [map_smul]
        rfl }
  exact ⟨l,by change (↑(f (L/L)) : ℝ) = 0; rw [div_self pos.ne',h]; rfl,
    by change (↑(f (M/L)) : ℝ) = 1; rw [k]; rfl⟩

end
end PolygonDissection.Research.RowGraph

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

open LeafPairTransport LeafSlotPairing LeafActualVD
open LeafActualCongruence LeafGeometricPairing
open Aligned LeafDirectionalBoundary
open scoped Real

open LeafComponentBalance

variable {m n : ℕ} {L M : ℝ} (a : Regular H m L) (b : Regular G n M)
variable {A : Subfield ℝ} (ha : 2 / (m : ℝ) ∈ allowed A) (hb : 2 / (n : ℝ) ∈ allowed A)
include a b ha hb

theorem demand_allowed (x : D.V) : demand D.source D.target D.angle x ∈ allowed A := by
  have one := one_allowed A
  have sum : angleSum D.source D.target D.angle x ∈ allowed A := by
    by_cases p : x ∈ D.leftSet
    · rw [D.bipartite.corner _ (.inl p),D.left_turn a.toEquiangular x p]
      exact (allowed A).sub_mem one ha
    by_cases q : x ∈ D.rightSet
    · rw [D.bipartite.corner _ (.inr q),D.right_turn b.toEquiangular x q]
      exact (allowed A).sub_mem one hb
    rcases D.bipartite.other x p q with e|e
    · rwa [e]
    rw [e,← one_add_one_eq_two]
    exact (allowed A).add_mem one one
  rw [D.bipartite.demand_eq]
  split
  · exact (allowed A).neg_mem sum
  exact sum

theorem angle_allowed (e : D.E) (tree : D.disk (D.cluster (D.source e))) :
    D.angle e ∈ allowed A :=
  tree_subgroup D.source D.target D.angle (allowed A) (D.demand_allowed a b ha hb) e
    ((D.disk_iff _).mp tree)

/-- If the two projected areas agree for all scalar projections, the
side ratio belongs to their field of linearity. The origins of the
two projections are arbitrary. -/
theorem ratio_of_transfer (o : Bool → Plane)
    (transport : ∀ l : ℝ →ₗ[A] ℝ,
      edgeFace D.t (shifted l (o false)) none = edgeFace D.s (shifted l (o true)) none) :
    M / L ∈ A := by
  by_contra out
  obtain ⟨l,zero,one⟩ := separate_lengths A a.pos out
  have e := transport l
  rw [D.left.shifted_area D.t l _ a ha,D.right.shifted_area D.s l _ b hb,zero,one] at e
  have hn := b.size
  have pos : 0 < (n:ℝ) * (slope (Aligned.step n) / 2) := by
    have := slope_pos hn
    positivity
  simp only [sq,zero_mul,mul_zero,mul_one,neg_inj] at e
  exact pos.ne e

/-- No selected family can concentrate all of its exceptional angles
on owners that send a common point to a common point. -/
theorem exceptional_witness (out : M / L ∉ A) {S : D.Cluster → Prop} (sel : D.Selection S)
    (u v : Plane) : ∃ e : D.E, S (D.cluster (D.source e)) ∧ D.angle e ∉ allowed A ∧
      (f e.val.1).toEquiv u ≠ v := by
  by_contra no
  let o (k : Bool) := if k then v else u
  refine out (D.ratio_of_transfer a b ha hb o (fun l => D.selected_transfer sel l o ?_))
  exact fun e h g => Classical.byContradiction (fun t => no ⟨e,h,g,t⟩)

theorem visible_of_separation (out : M / L ∉ A) : D.Visible := by
  by_contra no
  obtain ⟨e,tr,bad,_⟩ := D.exceptional_witness a b ha hb out (D.select_trees no) 0 0
  exact bad (D.angle_allowed a b ha hb e tr)

include D in
theorem field_bound (out : M / L ∉ A) : (m : ℤ) + n + 6 - W m n ≤ 4 * Fintype.card K := by
  have irr : Irrational (M / L) := by
    rintro ⟨q,h⟩
    apply out
    rw [← h]
    exact SubfieldClass.ratCast_mem _ _
  exact D.regular_bound a b irr (D.visible_of_separation a b ha hb out)

omit ha hb
include D

/-- The ordinary area identity for the actual pair, derived by the same
boundary computation with the identity scalar operator. -/
theorem area_eq :
    m * slope (Aligned.step m) * L^2 = n * slope (Aligned.step n) * M^2 := by
  let id' : ℝ →ₗ[(⊤ : Subfield ℝ)] ℝ := LinearMap.id
  have e := D.usual_transfer id'
  rw [D.left.outer_area D.t id' a (all_allowed _),D.right.outer_area D.s id' b (all_allowed _)] at e
  change -((m:ℝ) * (slope (Aligned.step m) / 2 * L^2)) =
    -((n:ℝ) * (slope (Aligned.step n) / 2 * M^2)) at e
  linarith
end Diagram

end
end PolygonDissection.Research.RowGraph
