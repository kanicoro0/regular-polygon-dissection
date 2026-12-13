import PolygonDissection.LeafCountCore
import PolygonDissection.LeafSlotPairing
import PolygonDissection.ReducedIncidence

/-! The existing incidence theorem discharges the only graph estimate
of the independently checkable finite leaf count. -/
namespace PolygonDissection.LeafComponentCount
open LeafPairTransport
universe u

theorem edgeLowerBound : LeafCountCore.EdgeLowerBound.{u} := by
  intro V E _ _ r u v hconn
  classical
  exact ReducedIncidence.connected_edge_lower_bound (K := ℚ) r u v hconn

theorem component_leaf_count {X : Type u} [Fintype X]
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) [Fintype (Leaf I)] (a : Leaf I) :
    (componentLeaves C I a).card = 2 :=
  LeafCountCore.component_leaf_count edgeLowerBound C I hC hI hfree a

theorem uniqueOther_of_involutions {X : Type u} [Fintype X]
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) :
    UniqueOther C I :=
  LeafCountCore.uniqueOther_of_involutions edgeLowerBound C I hC hI hfree


/-- The two geometric involutions and the congruence reversal bit
supply the entire leaf-pairing interface; both unique-other premises
are discharged by the finite component theorem. -/
theorem pairing_data_of_involutions {X : Type u} [Fintype X]
    (C I : X → X) (revC : X → Bool)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) (hr : ∀ a, revC (C a) = revC a) :
    ∃ p : Leaf I → Leaf I, ∃ rev : Leaf I → Bool,
      (∀ a, p a ≠ a) ∧ Function.Involutive p ∧
      (∀ a, rev (p a) = rev a) ∧
      (∀ a, Reach C I a.val (p a).val) ∧
      (∀ a b, Reach (LeafSlotPairing.lift C revC)
        (LeafSlotPairing.lift I (LeafSlotPairing.exactReverse I)) (a.val,b)
        ((p a).val,Bool.xor b (rev a))) := by
  have hsfree (d : X × Bool) : LeafSlotPairing.lift C revC d ≠ d := by
    intro h
    exact hfree d.1 (congrArg Prod.fst h)
  have hs := uniqueOther_of_involutions
    (LeafSlotPairing.lift C revC)
    (LeafSlotPairing.lift I (LeafSlotPairing.exactReverse I))
    (LeafSlotPairing.lift_involutive C revC hC hr)
    (LeafSlotPairing.lift_involutive I (LeafSlotPairing.exactReverse I) hI
      (LeafSlotPairing.exactReverse_invariant I hI)) hsfree
  exact LeafSlotPairing.pairing_data_canonical C I revC
    (uniqueOther_of_involutions C I hC hI hfree) hs hC hI hr

end PolygonDissection.LeafComponentCount
