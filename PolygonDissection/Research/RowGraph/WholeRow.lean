import PolygonDissection.Research.RowGraph.RimVisits
import PolygonDissection.Research.RowGraph.ClusterPaths

/-! # Unmarked blocks of an ordered wiring consist of whole sides -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafPairTransport LeafActualVD LeafSlotPairing LeafGeometricPairing
open scoped Classical
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I) {α : ℝ} (o : W.Ordered α)
include o

theorem unmarked {i : I} (free : ∀ j, W.block j = W.block i → ¬ W.mark j) :
    W.gap i ∧ W.next i = i ∧ W.len i = |if W.kind i then α else 1| := by
  obtain ⟨k,hk,g⟩ : ∃ k, W.next.SameCycle i k ∧ W.gap k := by
    by_contra! n
    obtain ⟨_,_,_,_,_,_,j,hj,m⟩ := o.folds i n
    exact free j (W.block_cycle hj).symm m
  have s {j} (h : W.next.SameCycle k j) : j = k := by
    have t := h.trans (Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _))
    apply (o.rim k g j h).2
    by_contra n
    exact free j (W.block_cycle (hk.trans h)).symm
      ⟨(o.rim k g j h).1.trans (o.rim k g _ t).1.symm,n⟩
  have hi := s hk.symm
  subst k
  have e := s (Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl W.next i))
  exact ⟨g,e,by rw [Track.len,← o.reset i g,e]⟩

end Wiring
namespace Diagram
open LeafVDComponent CornerDeletion
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

def slotLength (d : D.Slots) : ℝ :=
  Real.sqrt (sqDist (LeafActualPairing.p D.T D.S d.1)
    (LeafActualPairing.q D.T D.S d.1))

theorem slotLength_congruent (d) : D.slotLength (D.congruent d) = D.slotLength d :=
  congrArg Real.sqrt (across_length _ D.T.p D.T.q D.S.p D.S.q
    (LeafActualCongruence.congrEquiv_length D.T D.S f D.move) d.1)

theorem slotLength_coincident (d) : D.slotLength (D.coincident d) = D.slotLength d :=
  congrArg Real.sqrt (overlap_length _ _ _
    (EndpointGeometry.opposite_unique _ _ D.ht D.hs) d.1)

theorem constant_length {B : D.Cluster} (tree : D.disk B) {l : ℝ}
    (all : ∀ i b, D.cluster (D.site (i,b)) = B → D.physicalLength i = l)
    (d) (h : D.cluster (D.vertex d) = B) : D.slotLength d = l := by
  refine D.extend_tree_value tree D.slotLength l D.slotLength_congruent
    D.slotLength_coincident ?_ d h
  rintro ⟨i,b⟩ e
  rw [D.encode_val]
  exact all i b e

end Diagram

end
end PolygonDissection.Research.RowGraph
