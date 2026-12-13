import PolygonDissection.Research.RowGraph.Conditional

/-! # Keeping only boundaries supported on trees

Under failure of visibility, a whole edge and each of its matches
belong to trees at both ends or at neither. This uses endpoint
transport, without an assumption that each piece has a free edge.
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

open LeafPairTransport LeafSlotPairing LeafActualVD
open LeafActualCongruence LeafGeometricPairing
open scoped Real

abbrev AllEdges := Piece D.t ⊕ Piece D.s
def endGroup (x : D.AllEdges) (i : Bool) := D.cluster (D.vertex (x,i))

structure Selection (S : D.Cluster → Prop) : Prop where
  fixed : ∀ d : D.Ports, S (D.cluster (D.vertex d.val))
  both : ∀ x, S (D.endGroup x false) ↔ S (D.endGroup x true)

theorem select_all : D.Selection (fun _ => True) := ⟨fun _ => trivial,fun _ => Iff.rfl⟩

theorem select_trees (no : ¬ D.Visible) : D.Selection D.disk := by
  have fixed (d : D.Ports) : D.disk (D.cluster (D.vertex d.val)) :=
    Classical.byContradiction fun h => no ⟨d,h⟩
  have both (d : D.Slots) (tree : D.disk (D.cluster (D.vertex d))) :
      D.disk (D.cluster (D.vertex (flip d))) := by
    obtain ⟨a,r⟩ := D.tree_trace d tree
    have path : Reach D.congruent D.coincident (flip d) (flip a.val) :=
      map_reach _ _ _ _ flip (lift_flip _ _) (lift_flip _ _) r
    rw [← D.cluster_reach path]
    exact fixed ⟨flip a.val,(lift_flip D.cutEdge (exactReverse D.cutEdge) a.val).symm.trans
      (congrArg LeafSlotPairing.flip a.property)⟩
  exact ⟨fixed,fun x => ⟨both (x,false),both (x,true)⟩⟩

variable {S : D.Cluster → Prop} (sel : D.Selection S)

def selected (S : D.Cluster → Prop) (x : D.AllEdges) := S (D.endGroup x false)

abbrev matchEdge := congrEquiv D.T D.S f D.move

include sel in
theorem pick (x : D.AllEdges) (i : Bool) :
    D.selected S x ↔ S (D.endGroup x i) := by
  cases i
  · rfl
  exact sel.both x

include sel in
theorem select_match (x) :
    D.selected S (.inr (D.matchEdge x)) ↔ D.selected S (.inl x) := by
  let d : D.Slots := (.inl x,false)
  exact (D.pick sel _ (D.congruent d).2).trans (iff_of_eq (congrArg S (D.cluster_congruent d)))

include sel in
theorem select_cut (x) : D.selected S (D.cutEdge x) ↔ D.selected S x := by
  let d := (x,false)
  exact (D.pick sel _ (D.coincident d).2).trans
    (iff_of_eq (congrArg (S ∘ D.cluster) (I_vertex D.T D.S d)))

theorem cut_inv : Function.Involutive D.cutEdge :=
  overlap_involutive _ _ _ (EndpointGeometry.opposite_unique D.t D.s D.ht D.hs)

theorem cut_opposite {x} (ne : D.cutEdge x ≠ x) : Opp D.t D.s x (D.cutEdge x) := by
  change Opp _ _ x (LeafTrueEdges.overlap _ _ _ x)
  unfold LeafTrueEdges.overlap
  split
  · exact Classical.choose_spec _
  exact (ne (dif_neg ‹_›)).elim

include sel in
theorem select_free {x} (e : D.cutEdge x = x) : D.selected S x :=
  sel.fixed ⟨(x,false),(exactLift_fixed _ _).mpr e⟩

end Diagram

end
end PolygonDissection.Research.RowGraph
