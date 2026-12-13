import PolygonDissection.Research.RowGraph.Site

/-! # Genuine shared points of the outside boundary

We count physical points, independently of a cyclic parametrization,
a subdivision and a labelling of the corners. Off the subdivision at
most two cells meet, including the exterior cell. At a shared point
the exterior fills the only omitted sector.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

/-- A point of the outer boundary belonging to at least two pieces. -/
def Joint {K : Type*} (H : Set Plane) (P : K → Set Plane) (p : Plane) : Prop :=
  p ∈ frontier H ∧ ∃ i j, i ≠ j ∧ p ∈ P i ∧ p ∈ P j


namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable {p : Plane}
include B

omit [Fintype K] in
theorem piece_subset (i : K) : P i ⊆ H :=
  Set.Subset.trans (Set.subset_iUnion P i) (subset_of_eq B.cover)

omit [Fintype K] in
theorem on_piece (hp : p ∈ frontier H) (i : K) (hi : p ∈ P i) :
    p ∈ frontier (P i) := by
  rw [(B.pieces i).1.isClosed.frontier_eq]
  exact ⟨hi,fun h => hp.2 (interior_mono (B.piece_subset i) h)⟩

theorem joint_vertex (joint : Joint H P p) : p ∈ w.vertices := by
  obtain ⟨hp,i,j,ne,hi,hj⟩ := joint
  by_contra h
  have he : p ∈ withExterior H P none :=
    (B.closed none).frontier_subset (by rwa [Secant.outside_frontier B.host])
  have bad := B.two_owners w p h
    (some i) (some j) none (fun e => ne (Option.some.inj e)) hi hj he
  simp at bad

theorem exterior_sector (hp : p ∈ frontier H) (hv : p ∈ w.vertices) :
    ∃ d : Fiber D p, d.val.1 = none := by
  obtain ⟨d,e,h⟩ := CellIncidence.incident_owner D w.vertices w.boundary w.exactParams w.vertex_mem
    none p hv (by rwa [Secant.outside_frontier B.host])
  exact ⟨⟨_,h⟩,e⟩

theorem owner_sector (hp : p ∈ frontier H) (hv : p ∈ w.vertices) (i : K) (hi : p ∈ P i) :
    ∃ d : Fiber D p, d.val.1 = some i := by
  obtain ⟨d,e,h⟩ := CellIncidence.incident_owner D w.vertices w.boundary w.exactParams w.vertex_mem
    (some i) p hv (B.on_piece hp i hi)
  exact ⟨⟨_,h⟩,e⟩

theorem joint_active (joint : Joint H P p) : Active w p := by
  have hv := B.joint_vertex w joint
  obtain ⟨hp,i,j,n,hi,hj⟩ := joint
  obtain ⟨a,ha⟩ := B.exterior_sector w hp hv
  obtain ⟨b,hb⟩ := B.owner_sector w hp hv i hi
  obtain ⟨c,hc⟩ := B.owner_sector w hp hv j hj
  have three : 2 < Fintype.card (Fiber D p) := by
    rw [← Finset.card_univ]
    exact Finset.two_lt_card_iff.mpr ⟨a,b,c,Finset.mem_univ _,Finset.mem_univ _,
      Finset.mem_univ _,by rintro rfl; simp [ha] at hb,by rintro rfl; simp [ha] at hc,
      by rintro rfl; exact n (Option.some.inj (hb.symm.trans hc))⟩
  exact not_not.mp (fun no => three.ne (B.inactive_degree w hv no).symm)

theorem only_exterior (hp : p ∈ frontier H) (act : Active w p) {d : Fiber D p}
    (om : d ∈ omitted w p) : d.val.1 = none := by
  obtain ⟨a,ha⟩ := B.exterior_sector w hp (active_vertex w act)
  have m : a ∈ omitted w p :=
    Finset.mem_compl.mpr (fun c => ((sector_mem w a).mp c).1 ha)
  rw [Finset.card_le_one.mp (B.omitted_unique w act) _ om _ m,ha]

include w in
theorem joint_true (joint : Joint H P p) (i : K) (hi : p ∈ P i) :
    trueCorner (P i) p := by
  obtain ⟨d,hd⟩ := B.owner_sector w joint.1 (B.joint_vertex w joint) i hi
  have mem : d ∈ trueSectors D p := by
    by_contra no
    have := B.only_exterior w joint.1 (B.joint_active w joint) (Finset.mem_compl.mpr no)
    simp [hd] at this
  have true' := ((sector_mem w d).mp mem).2
  rw [EndpointGeometry.IsCorner,hd,d.property] at true'
  exact true'

theorem exterior_mark (hp : p ∈ frontier H) (act : Active w p)
    (notCorner : p ∉ corners w) : Mark w p := by
  obtain ⟨a,ha⟩ := B.exterior_sector w hp (active_vertex w act)
  exact (B.mark_iff w act).mpr ⟨a,fun t =>
    notCorner (a.property ▸ ((B.profile w).stop _ ha).mp t)⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
