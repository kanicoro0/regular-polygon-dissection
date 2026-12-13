import PolygonDissection.LeafRawVertexProfile
import PolygonDissection.LeafBoundaryRawReadout

/-! A point added by augmentation gives only true stops. At an old
point an exceptional real stop must be an interior branch. -/
namespace PolygonDissection.LeafRawPlacement.Raw

open Set ProblemStatement CommonEdgeOwners CellOwnerWitness CellFaceOrder
open CellAngularFiber CellAngleAccounting LeafAngleDemand LeafRigidCorners
open CellKernelCount CellKernelMarking CellKernelIntervals CellBoundaryChain
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

section Angles

variable (hclosed : ∀ i, IsClosed (Q i))
variable (hregular : ∀ i, closure (interior (Q i)) = Q i)
variable (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))

include hclosed hregular hdis in
theorem sector_positive (p : Plane) (d : Fiber w.data p) :
    0 < sectorAngle w.data p d := by
  apply sector_pos w.data p _ d
  exact arg_injective_at_vertex w.data
    (CellAngleArc.directed_left_all w.data w.vertices w.size w.distinct w.boundary
      w.intersections w.exactParams hclosed hregular) hdis p

include hclosed hregular hdis in
theorem sector_sum (p : Plane) [Fintype (Fiber w.data p)] (hp : p ∈ w.vertices) :
    ∑ d : Fiber w.data p, sectorAngle w.data p d = 2 * Real.pi := by
  letI : Nonempty (Fiber w.data p) := w.fiber_nonempty p hp
  exact LeafAngleSupply.full_local_sum w.data w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem hclosed hregular hdis p

end Angles

theorem start_mem_vertices (d : Occurrence w.n w.s) : w.data.start d ∈ w.vertices :=
  (CellIncidence.endpoint_membership w.data w.vertices w.exactParams d).1.2

theorem augmented_nonstop_is_interior
    (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (hclosed : ∀ i, IsClosed (Q i))
    (hregular : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    [∀ p : Plane, Fintype (Fiber w.data p)]
    (hbudget : ∀ p ∈ w.vertices,
      (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
        (w.budget corners c p : ℝ))
    (hext : ∀ p (e : Fiber w.data p), e.val.1 = none →
      Real.pi ≤ sectorAngle w.data p e ∧
        (p ∈ corners → Real.pi < sectorAngle w.data p e))
    (a : Retained w.data (augmented w.data corners))
    (hstop : CellBoundaryTrueReadout.stop w.data (augmented w.data corners) a = false) :
    keep w.data corners (w.data.start a.val) ∧
      ¬ onExterior w.data (w.data.start a.val) := by
  classical
  have ho := LeafBoundaryRawReadout.keep_of_augmented_nonstop w.data corners c hc
    w.vertices w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem
    a (hbudget _ (w.start_mem_vertices a.val)) hstop
  refine ⟨ho, ?_⟩
  intro he
  let p := w.data.start a.val
  have hp := w.start_mem_vertices a.val
  have hr : a.val.1 ≠ none := by
    intro hn
    simp [CellBoundaryTrueReadout.stop,hn] at hstop
  have hn : ¬ trueCorner (Q a.val.1) (w.data.start a.val) := by
    intro ht
    simp [CellBoundaryTrueReadout.stop,ht] at hstop
  obtain ⟨d,hd,hdo⟩ := he
  let e : Fiber w.data p := ⟨d,hd⟩
  have heta := hext p e hdo
  have htrue := retained_exterior_true w.data w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem p e ⟨a.val,rfl⟩ hdo hr
    (w.sector_positive hclosed hregular hdis p) (w.sector_sum hclosed hregular hdis p hp)
    heta.1 (ho.imp heta.2 id)
  exact hn htrue

end
end PolygonDissection.LeafRawPlacement.Raw

#print axioms PolygonDissection.LeafRawPlacement.Raw.augmented_nonstop_is_interior
