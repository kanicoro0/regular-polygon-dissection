import PolygonDissection.Research.RowGraph.Inner

/-! # Bijection between through links and actual marked positions -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
variable (h : RayUnique w)
local notation "σ" => follow w h
open Equiv.Perm
local notation "F" => Loose w
local notation "Δ" => roll w h

variable {p : Plane}

def through (i : X) := w.data.rho (σ i).val

theorem through_at (i : X) : w.data.start (through w h i) = w.edges.q i :=
  (w.data.rho_start _).trans (follow_point w h i)

theorem through_injective : Function.Injective (through w h) :=
  fun _ _ e => (σ).injective (Subtype.ext (w.data.rho.injective e))

include B

theorem unique_flat (hp : Active w p) {a b : O}
    (ha : w.data.start a = p) (hb : w.data.start b = p)
    (fa : ¬ EndpointGeometry.IsCorner w a) (fb : ¬ EndpointGeometry.IsCorner w b) : a = b := by
  have H (d : O) (hd : w.data.start d = p) (n : ¬EndpointGeometry.IsCorner w d) :
      (⟨d,hd⟩ : Fiber D p) ∈ omitted w p :=
    Finset.mem_compl.mpr (fun m => n ((sector_mem w _).mp m).2)
  exact congrArg Subtype.val
    (Finset.card_le_one.mp (B.omitted_unique w hp) _ (H _ ha fa) _ (H _ hb fb))

theorem through_mark {x : F} (m : ¬ Fold w h x.val) : Mark w (w.edges.q x.val) := by
  apply (B.mark_iff w (active_end w (looseEdges w x).val)).mpr
  exact ⟨⟨_,through_at w h x.val⟩,m⟩

theorem mark_through (m : Mark w p) :
    ∃! x : F, ¬ Fold w h x.val ∧ w.edges.q x.val = p := by
  obtain ⟨d,flatAt⟩ := (B.mark_iff w m.1).mp m
  let a := w.data.rho.symm d.val
  have eq : w.data.rho a = d.val := w.data.rho.apply_symm_apply _
  have ha : w.data.start a = p := by rw [← w.data.rho_start a,eq,d.property]
  have t : EndpointGeometry.IsCorner w a := by
    by_contra n
    exact w.data.rho_ne a (eq.trans (B.unique_flat w m.1 d.property ha flatAt n))
  let i := (σ).symm ⟨a,t⟩
  have hi : through w h i = d.val := by
    rw [through,show σ i = ⟨a,t⟩ from (σ).apply_symm_apply _]
    exact eq
  have n : ¬ Fold w h i := fun f => flatAt (hi ▸ (show EndpointGeometry.IsCorner w (through w h i) from f))
  obtain ⟨x,hx,_⟩ := B.mark_real w h n
  have endp := (through_at w h i).symm.trans ((congrArg w.data.start hi).trans d.property)
  refine ⟨x,⟨by rw [hx]; exact n,by rw [hx]; exact endp⟩,fun y hy => Subtype.ext ?_⟩
  rw [hx]
  apply through_injective w h
  exact B.unique_flat w m.1 ((through_at w h _).trans hy.2)
    ((through_at w h _).trans endp) hy.1 n

/-- Using the *ending* port of each through link avoids counting folds
at the same physical point, or counting both endpoints of the link. -/
def markEquiv (B : Tiling H P) :
    {x : F // ¬ Fold w h x.val} ≃ {p // Mark w p} := by
  apply Equiv.ofBijective (fun x => ⟨w.edges.q x.val.val, B.through_mark w h x.property⟩)
  constructor
  · intro x y e
    have eq : w.edges.q x.val.val = w.edges.q y.val.val := congrArg Subtype.val e
    exact Subtype.ext ((B.mark_through w h (B.through_mark w h y.property)).unique
      ⟨x.property,eq⟩ ⟨y.property,rfl⟩)
  intro p
  obtain ⟨x,⟨m,hp⟩,_⟩ := B.mark_through w h p.property
  exact ⟨⟨x,m⟩,Subtype.ext hp⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
