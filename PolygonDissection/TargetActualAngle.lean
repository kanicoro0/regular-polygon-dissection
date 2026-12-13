import PolygonDissection.TargetExteriorAngles
import PolygonDissection.CellAngularFiber

/-! Actual exterior angular values on the SAME raw vertex fiber
used for local angle sums and the later VD demand. Draft. -/
namespace PolygonDissection.TargetActualAngle
open Set AffineSectorTransport GeometricSubdivision
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellAngularFiber DirectedAngle RigidRayAction
open TargetCornerOwnership TargetExteriorAngles
noncomputable section
local instance (p : Plane) : Decidable (TargetSideSupport.SquareCorner p) := Classical.propDecidable _

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
  (D : Data n v s Q)

/-- The two rays of the exterior sector use the actual previous and
current face cells, with the previous one reversed. -/
theorem sector_eq_boundary_turn (p : Plane) (d : Fiber D p) :
    sectorAngle D p d =
      turn (displacement (D.finish d.val) p)
        (displacement (D.start (D.phi.symm d.val)) p) := by
  have he : (ccw D p d).val=D.twin (D.phi.symm d.val) := rfl
  change turn (displacement (D.finish d.val) (D.start d.val))
    (displacement (D.finish (ccw D p d).val) (D.start (ccw D p d).val))=_
  have h1 : D.start (D.twin (D.phi.symm d.val))=D.finish (D.phi.symm d.val) :=
    (D.twin_reverse _).1
  have h2 : D.finish (D.twin (D.phi.symm d.val))=D.start (D.phi.symm d.val) :=
    (D.twin_reverse _).2
  have h3 : D.finish (D.phi.symm d.val)=D.start d.val := by
    rw [← D.phi_endpoint (D.phi.symm d.val),Equiv.apply_symm_apply]
  rw [he,h1,h2,h3,d.property]

theorem exterior_neighbors (V : Finset Plane) (X : Set Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier X) (hclosed : IsClosed X)
    (p : Plane) (d : Fiber D p) (ho : d.val.1=none) :
    (D.phi.symm d.val).1=none ∧
      D.finish (D.phi.symm d.val)=p ∧
      D.start (D.phi.symm d.val)∈X ∧ p∈X ∧ D.finish d.val∈X ∧
      D.start (D.phi.symm d.val)≠p := by
  let e := D.phi.symm d.val
  have he : e.1=none := ho
  have hp : D.finish e=p := by
    rw [← D.phi_endpoint e]
    change D.start (D.phi (D.phi.symm d.val))=p
    rw [Equiv.apply_symm_apply,d.property]
  have hf := cell_boundary V hb hex e
  rw [he,hfront] at hf
  have hg := cell_boundary V hb hex d.val
  rw [ho,hfront] at hg
  have hA := hf (endpoint_membership D V hex e).1.1
  have hP := hg (endpoint_membership D V hex d.val).1.1
  have hB := hg (endpoint_membership D V hex d.val).2.1
  rw [hclosed.frontier_eq] at hA hP hB
  rw [d.property] at hP
  refine ⟨he,hp,hA.1,hP.1,hB.1,?_⟩
  exact fun h => D.nondegenerate e.1 e.2 (h.trans hp.symm)

/-- The actual square exterior sector is the complementary angle
of the target interior. Values use 30-degree units, just as the
existing LeafComponentBalance demand. -/
theorem raw_square_angle (V : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier (ProblemStatement.square 1))
    (hdis : Disjoint (ProblemStatement.square 1) (interior (Q none)))
    (hclosed : IsClosed (ProblemStatement.square 1))
    (hconv : Convex ℝ (ProblemStatement.square 1))
    (p : Plane) (d : Fiber D p) (ho : d.val.1=none) :
    sectorAngle D p d =
      (if TargetSideSupport.SquareCorner p then 9 else 6)*(Real.pi/6) := by
  obtain ⟨he,hp,hA,hP,hB,hne⟩ :=
    exterior_neighbors D V _ hb hex hfront hclosed p d ho
  have hi := TargetSideSupport.raw_square_clockwise D V hb hex hfront hdis
    hclosed hconv (D.phi.symm d.val) he
  have hj := TargetSideSupport.raw_square_clockwise D V hb hex hfront hdis
    hclosed hconv d.val ho
  rw [hp] at hi
  rw [d.property] at hj
  rw [sector_eq_boundary_turn]
  exact square_exterior _ _ _ hA hP hB hne hi hj

theorem raw_triangle_angle (V : Finset Plane) (a : ℝ) (ha : 0<a)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier (ProblemStatement.triangle a))
    (hdis : Disjoint (ProblemStatement.triangle a) (interior (Q none)))
    (p : Plane) (d : Fiber D p) (ho : d.val.1=none) :
    sectorAngle D p d =
      (if (∃ i : Fin 3, p=corner a i) then 10 else 6)*(Real.pi/6) := by
  obtain ⟨he,hp,hA,hP,hB,hne⟩ :=
    exterior_neighbors D V _ hb hex hfront (TargetTriangleSides.triangle_closed a ha) p d ho
  have hi := TargetTriangleSides.raw_triangle_clockwise D V a ha hb hex hfront hdis
    (D.phi.symm d.val) he
  have hj := TargetTriangleSides.raw_triangle_clockwise D V a ha hb hex hfront hdis d.val ho
  rw [hp] at hi
  rw [d.property] at hj
  rw [sector_eq_boundary_turn]
  exact triangle_exterior a ha _ _ _ hA hP hB hne hi hj

end
end PolygonDissection.TargetActualAngle
