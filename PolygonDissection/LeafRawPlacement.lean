import PolygonDissection.LeafActualAngleBridge
import PolygonDissection.CellKernelMarking

/-! The exact subdivision, true-edge system and angular readouts
share one raw witness of a placement. The constructor uses the
existing connected subdivision of a simple-polygon partition. -/
namespace PolygonDissection.LeafRawPlacement

open Set ProblemStatement CommonEdgeOwners CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence GeometricSubdivision LeafCornerOccurrences
open LeafActualCongruence LeafRealPieces LeafRealAngleFiber LeafVDCornerCoverage
noncomputable section

variable {A : Type*} [Fintype A]

structure Raw (Q : Option A → Set Plane) where
  n : Option A → ℕ
  v : ∀ i, Fin (n i) → Plane
  s : ∀ i, Fin (n i) → Finset ℝ
  data : Data n v s Q
  vertices : Finset Plane
  size : ∀ i, 3 ≤ n i
  distinct : ∀ i, Function.Injective (v i)
  boundary : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k
  intersections : ∀ i k l, k ≠ l →
    ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l))
  exactParams : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ vertices
  vertex_mem : ∀ i k, v i k ∈ vertices
  start_range : Set.range data.start = (vertices : Set Plane)
  rotation : ∀ a b, data.start a = data.start b → ∃ m : ℕ,
    ((data.rho : Occurrence n s → Occurrence n s)^[m]) a = b
  kernel_count : Fintype.card A = 3 →
    CellKernelCount.bCount data vertices + CellKernelCount.qCount data vertices = 4
  connected : ∀ a b, Relation.ReflTransGen
    (fun p q => ∃ d, data.start d = p ∧ data.finish d = q)
    (data.start a) (data.start b)

theorem exists_raw (X : Set Plane) (P : A → Set Plane)
    (hX : SimplePolygon X) (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    Nonempty (Raw (withExterior X P)) := by
  classical
  obtain ⟨n,v,s,D,_,vertices,_,hn,hv,hb,hs,hex,hmem,_,hrange,hrot,hreach,_,_,_,_,hcount⟩ :=
    CellKernelCount.dissection_euler_surplus X P hX hP hcover hdis
  exact ⟨⟨n,v,s,D,vertices,hn,hv,hb,hs,hex,hmem,hrange,hrot,hcount,hreach⟩⟩

namespace Raw
variable {Q : Option A → Set Plane} (w : Raw Q)

def edges : EdgeSystem Q (Corner w.data) :=
  rawEdges w.data w.vertices w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem

def cornerEquivalence : Corner w.data ≃ IntrinsicCorner Q :=
  actualEquiv w.data w.vertices w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem

theorem corner_coordinates (d : Corner w.data) :
    w.cornerEquivalence d = cornerCoordinates w.data d := rfl

theorem piece_start (i : A) (p : Plane) (hp : LeafRigidCorners.trueCorner (Q (some i)) p) :
    ∃ d, (piecesOnly w.edges).owner d = i ∧ (piecesOnly w.edges).p d = p :=
  restricted_starts w.edges Option.some (some_injective A)
    (raw_starts w.data w.vertices w.size w.distinct w.boundary w.intersections
      w.exactParams w.vertex_mem) i p hp

theorem fiber_nonempty (p : Plane) (hp : p ∈ w.vertices) :
    Nonempty (CellAngularFiber.Fiber w.data p) := by
  have he : p ∈ Set.range w.data.start := by rw [w.start_range]; exact hp
  obtain ⟨d,hd⟩ := he
  exact ⟨⟨d,hd⟩⟩

theorem keep_hits (corners : Finset Plane) (hcorner : ∃ p ∈ corners, p ∈ w.vertices) :
    ∀ i, ∃ d : FaceCell (w.s i), CellKernelMarking.keep w.data corners (w.data.start ⟨i,d⟩) :=
  CellKernelMarking.keep_hits w.data corners w.vertices w.size w.boundary w.exactParams
    w.vertex_mem w.start_range w.connected hcorner

open LeafAngleDemand CellAngularFiber CellAngleAccounting CellKernelCount
open scoped BigOperators

theorem triangle_budget {P : A → Set Plane} (a : ℝ) (ha : 0 < a)
    (w : Raw (withExterior (triangle a) P))
    (hX : SimplePolygon (triangle a)) (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = triangle a)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (p : Plane) (hp : p ∈ w.vertices) [Fintype (Fiber w.data p)]
    (mark : Bool) (hmark : mark = true ↔ ∃ i : Fin 3, p = TargetCornerOwnership.corner a i) :
    (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
      ((12 - 6 * (degree w.data p : ℤ) - (if mark then 4 else 0) : ℤ) : ℝ) := by
  letI : Nonempty (Fiber w.data p) := w.fiber_nonempty p hp
  obtain ⟨hc,hreg,_,hpair⟩ := withExterior_data (triangle a) P hX hP hcover hdis
  have hext := exterior_data (triangle a) hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hdisX : Disjoint (triangle a) (interior (withExterior (triangle a) P none)) := by
    change Disjoint _ (interior ((interior (triangle a))ᶜ))
    rw [hext.1]
    exact disjoint_compl_right
  exact triangle_demand w.data w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem hc hreg hpair p hp a ha mark hmark hext.2.2 hdisX

theorem square_budget {P : A → Set Plane} (w : Raw (withExterior (square 1) P))
    (hX : SimplePolygon (square 1)) (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = square 1)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (p : Plane) (hp : p ∈ w.vertices) [Fintype (Fiber w.data p)]
    (mark : Bool) (hmark : mark = true ↔ TargetSideSupport.SquareCorner p) :
    (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
      ((12 - 6 * (degree w.data p : ℤ) - (if mark then 3 else 0) : ℤ) : ℝ) := by
  letI : Nonempty (Fiber w.data p) := w.fiber_nonempty p hp
  obtain ⟨hc,hreg,_,hpair⟩ := withExterior_data (square 1) P hX hP hcover hdis
  have hext := exterior_data (square 1) hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hdisX : Disjoint (square 1) (interior (withExterior (square 1) P none)) := by
    change Disjoint _ (interior ((interior (square 1))ᶜ))
    rw [hext.1]
    exact disjoint_compl_right
  have hsq : square 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext x
    simp only [square, mem_setOf_eq, mem_prod, mem_Icc]
    tauto
  have hconv : Convex ℝ (square 1) := by
    rw [hsq]
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  exact square_demand w.data w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem hc hreg hpair p hp mark hmark hext.2.2 hdisX
    hX.1.isClosed hconv

/-- The true-angle functions are congruent for the same rigid maps
that act on the piece edge systems. The exterior has no matching. -/
theorem angles_congruent {Q R : Option A → Set Plane} (t : Raw Q) (s : Raw R)
    (hQt : ∀ i, IsClosed (Q i)) (hQr : ∀ i, closure (interior (Q i)) = Q i)
    (hSt : ∀ i, IsClosed (R i)) (hSr : ∀ i, closure (interior (R i)) = R i)
    (f : A → RigidMotion) (hf : ∀ i, (f i).toEquiv '' Q (some i) = R (some i))
    (c : RealCorner (Q := Q)) :
    realAngle s.data s.cornerEquivalence (LeafVDAngleBalance.intrinsicCongr f hf c) =
      realAngle t.data t.cornerEquivalence c :=
  LeafActualAngleBridge.actual_corner_angle_congr t.data s.data
    t.cornerEquivalence s.cornerEquivalence t.corner_coordinates s.corner_coordinates f hf
    t.vertices s.vertices t.boundary t.exactParams s.boundary s.exactParams s.vertex_mem
    (CellAngleArc.directed_left_all t.data t.vertices t.size t.distinct t.boundary
      t.intersections t.exactParams hQt hQr)
    (LeafAngleSupply.outward_right_germ t.data t.vertices t.size t.distinct t.boundary
      t.intersections t.exactParams hQt hQr)
    (CellAngleArc.directed_left_all s.data s.vertices s.size s.distinct s.boundary
      s.intersections s.exactParams hSt hSr)
    (LeafAngleSupply.outward_right_germ s.data s.vertices s.size s.distinct s.boundary
      s.intersections s.exactParams hSt hSr) c

end Raw
end
end PolygonDissection.LeafRawPlacement

#print axioms PolygonDissection.LeafRawPlacement.exists_raw
#print axioms PolygonDissection.LeafRawPlacement.Raw.piece_start

#print axioms PolygonDissection.LeafRawPlacement.Raw.triangle_budget
#print axioms PolygonDissection.LeafRawPlacement.Raw.square_budget

#print axioms PolygonDissection.LeafRawPlacement.Raw.angles_congruent
