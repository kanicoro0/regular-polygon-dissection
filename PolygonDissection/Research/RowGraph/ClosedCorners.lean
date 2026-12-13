import PolygonDissection.Research.RowGraph.SideChain
import PolygonDissection.Research.RowGraph.RegularHull
import PolygonDissection.Research.RowGraph.FaceWalk

/-! # When a cycle exhausts the corners of a simple piece

An undirected subgraph of the true edges with two different
neighbours at each of its vertices is already the full boundary.
The argument uses the actual face permutation.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
open LeafTrueRuns
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
    (w : Raw (withExterior H P)) {i : K}
local notation "D" => w.data
local notation "X" => Corner w.data
local notation "τ" => truePerm w.data

theorem same_start {d e : X} (a : w.edges.owner d = w.edges.owner e)
    (b : w.edges.p d = w.edges.p e) : d = e :=
  Subtype.ext (LeafRawBridge.raw_owner_start_injective D _ _ a b)

theorem adjacent_edge {d : X} {z : Plane} (o : w.edges.owner d = some i)
    (e : trueEdge (P i) (w.edges.p d) z) :
    z = w.edges.q d ∨ z = w.edges.p ((τ).symm d) := by
  obtain ⟨j,own,h|h⟩ := w.edges.covers (some i) _ _ e
  · have := same_start w (own.trans o.symm) h.1
    exact Or.inl (this ▸ h.2.symm)
  have ej : τ j = d := same_start w ((nextTrue_owner _ _).trans (own.trans o.symm)) h.2
  rw [← ej,Equiv.symm_apply_apply]
  exact Or.inr h.1.symm

theorem two_neighbors {d : X} {u v : Plane} (o : w.edges.owner d = some i)
    (a : trueEdge (P i) (w.edges.p d) u) (b : trueEdge (P i) (w.edges.p d) v) (ne : u ≠ v) :
    w.edges.q d = u ∨ w.edges.q d = v := by
  rcases adjacent_edge w o a with f|f
  · exact Or.inl f.symm
  rcases adjacent_edge w o b with g|g
  · exact Or.inr g.symm
  exact (ne (f.trans g.symm)).elim

include w in
theorem closed_corners {R : Plane → Prop} (seed : ∃ x, R x)
    (two : ∀ x, R x → ∃ y z, y ≠ z ∧ R y ∧ R z ∧ trueEdge (P i) x y ∧ trueEdge (P i) x z)
    {p : Plane} (c : trueCorner (P i) p) : R p := by
  obtain ⟨x,hx⟩ := seed
  obtain ⟨_,_,_,_,_,e,_⟩ := two x hx
  obtain ⟨s,hs⟩ := (face_corners w (some i)).surjective ⟨x,e.2.1⟩
  obtain ⟨t,ht⟩ := (face_corners w (some i)).surjective ⟨p,c⟩
  have h : w.edges.p s.val = x := congrArg Subtype.val hs
  rw [← show w.edges.p t.val = p from congrArg Subtype.val ht]
  have start : R (w.edges.p s.val) := h.symm ▸ hx
  apply face_induction w (some i) (p := fun d => R (w.edges.p d.val)) _ (s := s) start t
  intro d hd
  obtain ⟨y,z,n,h₁,h₂,a,b⟩ := two _ hd
  change R (w.edges.q d.val)
  rcases two_neighbors w (d := d.val) d.property a b n with u|u
  · exact u ▸ h₁
  exact u ▸ h₂

include w in
theorem quadrilateral {a b c d x : Plane}
    (ab : trueEdge (P i) a b) (bc : trueEdge (P i) b c)
    (cd : trueEdge (P i) c d) (da : trueEdge (P i) d a)
    (ac : a ≠ c) (bd : b ≠ d) (v : trueCorner (P i) x) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  apply closed_corners w (R := fun x => x = a ∨ x = b ∨ x = c ∨ x = d) ⟨a,.inl rfl⟩ _ v
  rintro _ (rfl|rfl|rfl|rfl)
  · exact ⟨b,d,bd,by simp,by simp,ab,RegularHull.reverse da⟩
  · exact ⟨a,c,ac,by simp,by simp,RegularHull.reverse ab,bc⟩
  · exact ⟨b,d,bd,by simp,by simp,RegularHull.reverse bc,cd⟩
  · exact ⟨a,c,ac,by simp,by simp,da,RegularHull.reverse cd⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
