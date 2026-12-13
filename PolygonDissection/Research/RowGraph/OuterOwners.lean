import PolygonDissection.Research.RowGraph.RimContact

/-! # The actual cyclic word of boundary owners

Every side of the exterior face in the common subdivision has a
unique twin. Its owner is a piece. The two names adjacent to a
vertex differ exactly at the physical joints. No generic-position
hypothesis on the pieces is needed.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
open CellFaceOrder
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "U" => FaceCell (w.s none)
local notation "σ" => w.data.face none

def outsideCell (d : U) : O := ⟨none,d⟩

def start (d : U) := w.data.start (outsideCell w d)

theorem cells (i : Option K) : Nonempty (FaceCell (w.s i)) :=
  CellIncidence.face_nonempty D w.vertices w.size w.boundary w.exactParams w.vertex_mem i

theorem owner_exists (d : U) :
    ∃ i : K, (w.data.twin (outsideCell w d)).1 = some i :=
  Option.ne_none_iff_exists'.mp (w.data.twin_other (outsideCell w d))

def owner (d : U) : K := (owner_exists w d).choose

theorem owner_eq (d : U) : (w.data.twin (outsideCell w d)).1 = some (owner w d) :=
  (owner_exists w d).choose_spec

theorem start_inj : Function.Injective (start w) :=
  w.data.start_injective none

theorem advance_point (d : U) : start w (σ d) = w.data.finish (outsideCell w d) :=
  w.data.phi_endpoint (outsideCell w d)

theorem adjacent_owner (d : U) :
    (w.data.rho (outsideCell w (σ d))).1 = some (owner w (σ d)) := owner_eq w _

theorem same_two (d : U) (e : owner w d = owner w (σ d)) :
    w.data.rho (outsideCell w (σ d)) = w.data.twin (outsideCell w d) := by
  apply LeafRawBridge.raw_owner_start_injective D
  · rw [adjacent_owner,owner_eq,e]
  rw [w.data.rho_start]
  exact (advance_point w d).trans (w.data.twin_reverse _).1.symm

theorem rotation_pair (d : U) (e : owner w d = owner w (σ d)) (a : O)
    (ha : w.data.start a = start w (σ d)) :
    a = outsideCell w (σ d) ∨ a = w.data.twin (outsideCell w d) := by
  have turn : w.data.rho (w.data.twin (outsideCell w d)) = outsideCell w (σ d) := by
    change w.data.phi (w.data.twin (w.data.twin _)) = _
    rw [w.data.twin_involutive]
    rfl
  obtain ⟨m,hm⟩ := w.rotation (outsideCell w (σ d)) a ha.symm
  rw [← hm]
  clear ha hm
  induction m with
  | zero => exact .inl rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with l|r
    · exact .inr (by rw [l,same_two w d e])
    exact .inl (by rw [r,turn])

include B

theorem start_rim (d : U) : start w d ∈ frontier H := by
  rw [← Secant.outside_frontier (P := P) B.host]
  exact w.start_frontier (outsideCell w d)

theorem owner_mem (d : U) :
    start w d ∈ P (owner w d) ∧ start w (σ d) ∈ P (owner w d) := by
  let a := w.data.twin (outsideCell w d)
  have e : a.1 = some (owner w d) := owner_eq w d
  have he : (w.data.phi a).1 = some (owner w d) := e
  have h₁ := w.start_frontier (w.data.phi a)
  have h₂ := w.start_frontier a
  rw [he,w.data.phi_endpoint] at h₁
  rw [e] at h₂
  rw [show w.data.finish a = start w d from (w.data.twin_reverse (outsideCell w d)).2] at h₁
  rw [show w.data.start a = start w (σ d) from
    (w.data.twin_reverse (outsideCell w d)).1.trans (advance_point w d).symm] at h₂
  exact ⟨(B.pieces _).1.isClosed.frontier_subset h₁,(B.pieces _).1.isClosed.frontier_subset h₂⟩

theorem joint_iff (d : U) :
    Joint H P (start w (σ d)) ↔ owner w d ≠ owner w (σ d) := by
  refine ⟨?_,fun ne => ⟨B.start_rim w _,_,_,ne,(B.owner_mem w d).2,(B.owner_mem w _).1⟩⟩
  intro j eq
  have one (i : K) (hi : start w (σ d) ∈ P i) : i = owner w d := by
    obtain ⟨a,ha⟩ := B.owner_sector w j.1 (B.joint_vertex w j) i hi
    rcases rotation_pair w d eq a.val a.property with h|h
    · rw [h] at ha
      contradiction
    rw [h,owner_eq] at ha
    exact (Option.some.inj ha).symm
  obtain ⟨i,l,ne,hi,hl⟩ := j.2
  exact ne ((one i hi).trans (one l hl).symm)

theorem starts_cover {z : Plane} (hv : z ∈ w.vertices) (hp : z ∈ frontier H) :
    ∃ d, start w d = z := by
  obtain ⟨⟨⟨i,d⟩,h⟩,e⟩ := B.exterior_sector w hp hv
  change i = none at e
  subst i
  exact ⟨d,h⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
