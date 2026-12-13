import PolygonDissection.Research.RowGraph.ClassPartition
import PolygonDissection.Research.RowGraph.TreeCircuit
import PolygonDissection.Research.RowGraph.Angle

/-! # From cut classes to vertex components

Group the path statistics by the component of the *physical* site.
Every original corner contributes exactly two visits of the right
kind, every straight site exactly one mark.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

open Finset

theorem count_fibre {X Y V : Type*} [Fintype X] (f : X → Y) (y : Y)
    (r : X → Prop) [DecidablePred r] (g : X → V) (S : Finset V)
    (into : ∀ x, f x = y → r x → g x ∈ S)
    (each : ∀ v ∈ S, ∃! x, f x = y ∧ r x ∧ g x = v) :
    fibre f (fun x => if r x then 1 else 0) y = S.card := by
  rw [fibre,sum_boole,Nat.cast_id]
  apply card_bij (fun x _ => g x)
  · exact fun x hx => into x (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
  · intro x hx u hu e
    apply (each (g x) (into x (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2)).unique
    · exact ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2,rfl⟩
    exact ⟨(mem_filter.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2,e.symm⟩
  intro v hv
  obtain ⟨x,⟨h,r',e⟩,_⟩ := each v hv
  exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,r'⟩,e⟩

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

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
open Finset

abbrev Cluster := ↥(components D.source D.target univ)
def cluster (x : D.V) : D.Cluster := ⟨component D.source D.target x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem cluster_onto : Function.Surjective D.cluster := by
  rintro ⟨C,hC⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp hC
  exact ⟨x,rfl⟩

theorem cluster_iff (x : D.V) (C : D.Cluster) : D.cluster x = C ↔ x ∈ C.val := by
  obtain ⟨r,rfl⟩ := D.cluster_onto C
  rw [Subtype.ext_iff]
  exact (component_eq_iff D.source D.target r x).trans (mem_component _ _ _ _).symm

theorem cluster_edge (e) : D.cluster (D.source e) = D.cluster (D.target e) :=
  Subtype.ext ((component_eq_iff _ _ _ _).mpr (.single ⟨e,.inr ⟨rfl,rfl⟩⟩))

theorem cluster_closed (C : D.Cluster) (e) : D.source e ∈ C.val ↔ D.target e ∈ C.val := by
  rw [← D.cluster_iff,← D.cluster_iff,D.cluster_edge]

theorem cluster_congruent (d) : D.cluster (D.vertex (D.congruent d)) = D.cluster (D.vertex d) := by
  rcases C_ends _ _ _ D.move d with ⟨s,t⟩|⟨s,t⟩
  · exact (congrArg D.cluster t).trans ((D.cluster_edge _).symm.trans (congrArg D.cluster s).symm)
  exact (congrArg D.cluster t).trans ((D.cluster_edge _).trans (congrArg D.cluster s).symm)

theorem cluster_reach {x y : D.Slots} (r : Reach D.congruent D.coincident x y) :
    D.cluster (D.vertex y) = D.cluster (D.vertex x) :=
  reach_invariant _ _ (D.cluster ∘ D.vertex) D.cluster_congruent
    (fun _ => congrArg D.cluster (I_vertex D.T D.S _)) r

/-- Both levels of transport, before and after the cancellation of
whole overlaps, preserve the same vertex component. -/
theorem home_move (d) : D.cluster (D.site ((N).move d)) = D.cluster (D.site d) := by
  rw [site,D.wire_move]
  exact D.cluster_reach (partner_spec _ _ D.unique _).2

theorem home_constant {d e} (eq : (N).cut.cls d = (N).cut.cls e) :
    D.cluster (D.site d) = D.cluster (D.site e) :=
  (reach_invariant _ _ (D.cluster ∘ D.site) (D.home_move p)
    (fun x => congrArg D.cluster (D.site_join p x)) (((N).cut.cls_eq d e).mp eq)).symm

def tag : F → D.Cluster :=
  Quotient.lift (fun d => D.cluster (D.site d))
    (fun _ _ e => D.home_constant p ((Cut.cls_eq _ _ _).mpr e))

theorem tag_eq (d) (C : D.Cluster) : D.tag p ((N).cut.cls d) = C ↔ D.site d ∈ C.val :=
  D.cluster_iff _ _

def atCluster (C : D.Cluster) (g : WalkData → ℕ) :=
  fibre (D.tag p) (fun c => g ((N).record c)) C

theorem sum_clusters (g) : ∑ C, D.atCluster p C g = (N).tally g := sum_fibre _ _

theorem site_marks (C : D.Cluster) :
    D.atCluster p C WalkData.marks = (C.val ∩ D.marks).card := by
  unfold atCluster
  simp only [Wiring.record,fibre_comp]
  apply count_fibre _ _ _ (fun i => D.site (i,true))
  · exact fun i hi mi => Finset.mem_inter.mpr ⟨(D.tag_eq p _ _).mp hi,D.actual_mark p i mi⟩
  intro v hv
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
  obtain ⟨i,⟨mi,e⟩,un⟩ := D.single_mark p v b
  refine ⟨i,⟨(D.tag_eq p _ _).mpr (e.symm ▸ a),mi,e⟩,?_⟩
  exact fun j hj => un j hj.2

def hostSet (k : Bool) := if k then D.rightSet else D.leftSet
theorem host_iff (x) (k) : x ∈ D.hostSet k ↔ (x ∈ D.leftSet ∨ x ∈ D.rightSet) ∧ D.side x = k := by
  rw [hostSet,D.mem_left,D.mem_right]
  cases k <;> simp only [Bool.false_eq_true,if_false,if_true,D.mem_left,D.mem_right] <;>
    cases D.side x <;> simp

theorem site_visits (C : D.Cluster) (k : Bool) :
    D.atCluster p C (fun d => d.visits k) = 2 * (C.val ∩ D.hostSet k).card := by
  unfold atCluster
  simp only [Wiring.record,fibre_comp]
  have count : 2 * (C.val ∩ D.hostSet k).card =
      ((C.val ∩ D.hostSet k) ×ˢ (univ : Finset Bool)).card := by
    rw [card_product,card_univ,Fintype.card_bool,mul_comm]
  rw [count]
  refine @count_fibre _ _ _ _ _ _ _ ?_ (fun d => (D.site d,d.2)) _ ?_ ?_
  · rintro ⟨i,b⟩ he ⟨fix,t⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨(D.tag_eq p _ _).mp he,(D.host_iff _ _).mpr
      ⟨D.fixed_at_corner p i b fix,(D.wire_kind p _).symm.trans t⟩⟩,mem_univ _⟩
  rintro ⟨v,b⟩ hv
  obtain ⟨a,c⟩ := Finset.mem_inter.mp (Finset.mem_product.mp hv).1
  obtain ⟨corner,shore⟩ := (D.host_iff v k).mp c
  obtain ⟨i,⟨fix,e⟩,un⟩ := D.two_ends p v corner b
  have eq : (N).kind i = k := (D.wire_kind p (i,b)).trans ((congrArg D.side e).trans shore)
  refine ⟨(i,b),⟨(D.tag_eq p _ _).mpr (e.symm ▸ a),⟨fix,eq⟩,Prod.ext e rfl⟩,?_⟩
  rintro ⟨j,t⟩ ⟨_,⟨fj,_⟩,ej⟩
  have tb : t = b := congrArg Prod.snd ej
  subst t
  exact Prod.ext (un j ⟨fj,congrArg Prod.fst ej⟩) rfl

theorem sum_card (S : Finset D.V) : ∑ C : D.Cluster, (C.val ∩ S).card = S.card := by
  rw [← sum_card_components D.source D.target S]
  exact (Finset.sum_subtype _ (fun _ => Iff.rfl) (fun C => (C ∩ S).card)).symm

theorem sum_chi : ∑ C : D.Cluster, chi D.source C.val = euler D.V D.E := by
  have h := CornerDeletion.sum_chi D.source D.target univ (fun _ => mem_univ _) (fun _ => mem_univ _)
  rw [Finset.card_univ] at h
  exact (Finset.sum_subtype _ (fun _ => Iff.rfl) (chi D.source)).symm.trans h

theorem tally_marks : (N).tally WalkData.marks = D.marks.card := by
  rw [← D.sum_clusters]
  simp only [D.site_marks,D.sum_card]

theorem tally_visits (k : Bool) : (N).tally (fun d => d.visits k) = 2 * (D.hostSet k).card := by
  rw [← D.sum_clusters]
  simp only [D.site_visits,← mul_sum,D.sum_card]

end Diagram

end
end PolygonDissection.Research.RowGraph
