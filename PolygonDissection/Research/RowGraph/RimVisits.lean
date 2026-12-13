import PolygonDissection.Research.RowGraph.JointCount
import PolygonDissection.Research.RowGraph.RimBlocks

/-! # A boundary mark in a tree reaches a corner of the same host

At a shared point on an open side the straight link is in a row
meeting the exterior. At such a mark the convex chord lies in the
boundary. In a tree the link lies on an open path. Row
separation then tells which host its two ends belong to.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

theorem Wiring.block_cycle {I : Type*} [Fintype I] (W : Wiring I) {x y}
    (s : W.next.SameCycle x y) : W.block x = W.block y := by
  obtain ⟨n,rfl⟩ := s.exists_nat_pow_eq
  clear s
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,W.block_next,ih]

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)
open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))


theorem rim_block₁ (i : Loose D.t) (m : (N).mark (.inl i)) (e : D.t.edges.q i.val ∈ frontier H) :
    ∃ d, (N).join d = d ∧ (N).block d.1 = (N).block (.inl i) ∧ (N).kind d.1 = false := by
  have rim := D.left.rim_at_mark D.t D.ht ((D.mark_left p i).mp m) e
  obtain ⟨a,link⟩ := (D.left.has_gap D.t D.ht i).mp rim
  let j := RowGraph.gap D.t D.ht a
  refine ⟨(.inl j,true),(D.fix₁ p j true).mpr ((join_fixed D.t D.ht _).mpr
    (missing_gap _ _ _)),?_,D.wire_kind p (.inl j,true)⟩
  symm
  apply (N).block_cycle
  change ((N).toTrack.next).SameCycle (.inl i) (.inl j)
  rw [D.wire_track,tracks,(Track.inl _ _).cycle]
  exact link

theorem rim_block₂ (i : Loose D.s) (m : (N).mark (.inr i)) (e : D.s.edges.q i.val ∈ frontier G) :
    ∃ d, (N).join d = d ∧ (N).block d.1 = (N).block (.inr i) ∧ (N).kind d.1 = true := by
  have rim := D.right.rim_at_mark D.s D.hs ((D.mark_right p i).mp m) e
  obtain ⟨a,link⟩ := (D.right.has_gap D.s D.hs i).mp rim
  let j := RowGraph.gap D.s D.hs a
  refine ⟨(.inr j,true),(D.fix₂ p j true).mpr ((join_fixed D.s D.hs _).mpr
    (missing_gap _ _ _)),?_,D.wire_kind p (.inr j,true)⟩
  symm
  apply (N).block_cycle
  change ((N).toTrack.next).SameCycle (.inr i) (.inr j)
  rw [D.wire_track,tracks,(Track.inr _ _).cycle]
  exact link

theorem joint_block {k : Bool} {i : D.Intervals} (m : (N).mark i)
    (j : D.site (i,true) ∈ D.joints k) :
    ∃ d, (N).join d = d ∧ (N).block d.1 = (N).block i ∧ (N).kind d.1 = k := by
  obtain ⟨s,e⟩ := (D.mem_joints _ _).mp j
  subst k
  cases i with
  | inl i =>
    change Joint H P (D.t.edges.q i.val) at e
    exact D.rim_block₁ p i m e.1
  | inr i =>
    change Joint G Q (D.s.edges.q i.val) at e
    exact D.rim_block₂ p i m e.1

/-- If the rows are separated, any path in a vertex tree detects
exactly the shores present in that tree. This includes paths starting
on an internal row. No bound on the number of pieces is needed. -/
theorem tree_shore (sep : (N).Separated) {C : D.Cluster} (tree : D.disk C)
    {c : F} (tag : D.tag p c = C) (k : Bool) :
    ((N).part ((N).district c)).Meets k ↔ 0 < (C.val ∩ D.hostSet k).card := by
  let col (t : F) := ((N).part ((N).district t)).Meets k
  have test d (h : (N).join d = d) : col ((N).cut.cls d) ↔ D.side (D.site d) = k := by
    rw [← D.wire_kind p d]
    change ((N).part ((N).block d.1)).Meets k ↔ _
    rw [Wiring.meets_iff]
    exact ⟨fun ⟨e,i,j,r⟩ => ((N).one_shore sep h j i.symm).trans r,fun r => ⟨d,rfl,h,r⟩⟩
  rw [← D.has_visit p]
  constructor
  · intro m
    have live := D.tree_open p c (tag.symm ▸ tree)
    rw [Wiring.is_closed] at live
    push_neg at live
    obtain ⟨d,h,hd⟩ := live
    have e := (test d hd).mp (h.symm ▸ (show col c from m))
    exact ⟨c,tag,((N).visit_iff c k).mpr ⟨d,h,hd,(D.wire_kind p d).trans e⟩⟩
  rintro ⟨t,ht,v⟩
  obtain ⟨d,h,hd,kd⟩ := ((N).visit_iff _ _).mp v
  have e : col c = col ((N).cut.cls d) := D.tree_paint p tree col (by
    intro i j fi fj ij
    exact propext (by rw [test i fi,test j fj,ij])) tag ((congrArg (D.tag p) h).trans ht)
  exact Eq.mpr e ((test _ hd).mpr ((D.wire_kind p d).symm.trans kd))

theorem no_mixed_tree (sep : (N).Separated) {C : D.Cluster} (mix : D.mixed C) :
    ¬ D.disk C := by
  intro tree
  obtain ⟨c,e,_⟩ := (D.visits_left p _).mpr mix.1
  exact sep _ ⟨(D.tree_shore p sep tree e false).mpr mix.1,
    (D.tree_shore p sep tree e true).mpr mix.2⟩

theorem joint_tree (sep : (N).Separated) {C : D.Cluster} (tree : D.disk C)
    {k : Bool} {x : D.V} (mem : x ∈ C.val) (j : x ∈ D.joints k) :
    0 < (C.val ∩ D.hostSet k).card := by
  rcases D.joint_type j with cor|mark
  · exact Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨mem,cor⟩⟩
  obtain ⟨i,⟨hi,rfl⟩,_⟩ := D.single_mark p x mark
  let c := (N).cut.cls (i,true)
  have tag : D.tag p c = C := (D.tag_eq p _ _).mpr mem
  obtain ⟨d,fd,bd,kd⟩ := D.joint_block p hi j
  exact (D.tree_shore p sep tree tag k).mp (((N).meets_iff _ _).mpr ⟨d,bd,fd,kd⟩)

end Diagram

end
end PolygonDissection.Research.RowGraph
