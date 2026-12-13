import PolygonDissection.Research.RowGraph.Drawing
import PolygonDissection.Research.RowGraph.Actual

/-! # Keep both endpoints of the actual transported intervals

The free edges of the two placements are the base of the same
slots on which the actual congruences and full coincidences act.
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

abbrev cutEdge := LeafActualPairing.I D.T D.S
abbrev coincident := Is D.T D.S
abbrev congruent := Cs D.T D.S f D.move
abbrev Ports := Leaf D.coincident
abbrev localLink := J D.t D.s D.ht D.hs

theorem coincident_inv : Function.Involutive D.coincident := by
  have e : Function.Involutive D.cutEdge := overlap_involutive _ _ _
    (EndpointGeometry.opposite_unique D.t D.s D.ht D.hs)
  exact lift_involutive _ _ e (exactReverse_invariant _ e)

theorem congruent_inv : Function.Involutive D.congruent := Cs_involutive _ _ _ _

theorem congruent_free (d) : D.congruent d ≠ d := by
  intro e
  have h := Cs_placement D.T D.S f D.move d
  rw [show Cs D.T D.S f D.move d = d from e] at h
  exact Bool.not_ne_self _ h.symm

theorem unique : UniqueOther D.congruent D.coincident :=
  PairPeriod.finite _ _ D.congruent_inv D.coincident_inv D.congruent_free

abbrev matePort := partner D.congruent D.coincident D.unique

/-- No indexing choices enter the conversion of local endpoints. -/
def encode : D.Intervals × Bool ≃ D.Ports :=
  ((Equiv.sumProdDistrib _ _ _).trans
    (Equiv.sumCongr (looseFlags D.t) (looseFlags D.s))).trans
    (unpackShores D.t D.s D.ht D.hs).symm

def ends := leafSlots D.cutEdge D.coincident (exactLift_fixed _)

def project (i : D.Intervals) := (D.ends.symm (D.encode (i,false))).1

theorem encode_slot (i : D.Intervals) (b : Bool) :
    D.encode (i,b) = D.ends (D.project i,b) := by cases i <;> rfl

theorem encode_val (i : D.Intervals) (b : Bool) :
    (D.encode (i,b)).val = ((D.project i).val,b) := by rw [D.encode_slot]; rfl

def base : D.Intervals ≃ Leaf D.cutEdge := by
  apply Equiv.ofBijective D.project
  constructor
  · intro x y h
    exact congrArg Prod.fst (D.encode.injective ((D.encode_slot x false).trans
      ((congrArg (fun z => D.ends (z,false)) h).trans (D.encode_slot y false).symm)))
  intro t
  obtain ⟨⟨x,b⟩,e⟩ := D.encode.surjective (D.ends (t,false))
  exact ⟨x,congrArg Prod.fst (D.ends.injective ((D.encode_slot x b).symm.trans e))⟩

theorem site_side (L : ℝ) (i : D.Intervals) (b : Bool) :
    D.side (D.vertex (D.encode (i,b)).val) = (D.tracks L).kind i := by cases i <;> rfl

def physicalLength (i : D.Intervals) :=
  Real.sqrt (sqDist (LeafActualPairing.p D.T D.S (D.base i).val)
    (LeafActualPairing.q D.T D.S (D.base i).val))

theorem read_length {L : ℝ} (p : 0 < L) (i : D.Intervals) :
    (D.tracks L).len i = D.physicalLength i / L := by
  cases i with
  | inl i => exact D.axes₁.drawn_length (k := false) p i
  | inr i => exact D.axes₂.drawn_length (k := true) p i

theorem link_encode {L : ℝ} (p : 0 < L) (d : D.Intervals × Bool) :
    D.encode ((D.tracks L).join d) = D.localLink (D.encode d) := by
  let g := unpackShores D.t D.s D.ht D.hs
  apply g.injective
  have unpack (x : D.Intervals × Bool) :
      g (D.encode x) = (Equiv.sumProdDistrib _ _ _ x).map (looseFlags D.t) (looseFlags D.s) :=
    g.apply_symm_apply _
  rw [show D.localLink (D.encode d) = g.symm ((g (D.encode d)).map (localJoin D.t D.ht)
    (localJoin D.s D.hs)) from rfl,g.apply_symm_apply,unpack,unpack]
  suffices ∀ i b, (Equiv.sumProdDistrib _ _ _ ((D.tracks L).join ((D.tracks L).port i b))).map
      (looseFlags D.t) (looseFlags D.s) =
      ((Equiv.sumProdDistrib _ _ _ ((D.tracks L).port i b)).map (looseFlags D.t)
        (looseFlags D.s)).map (localJoin D.t D.ht) (localJoin D.s D.hs) from
    (D.tracks L).port_at d ▸ this ((D.tracks L).node d) d.2
  rintro (i|i) b
  · have e := D.axes₁.join (k := false) p ((D.axes₁.draw L false).port i b)
    rw [Track.join_port] at e ⊢
    by_cases a : (D.axes₁.draw L false).gap i
    · rw [if_pos a] at e
      rw [if_pos (show (D.tracks L).gap (.inl i) from a)]
      cases b <;> exact congrArg Sum.inl e
    rw [if_neg a] at e
    rw [if_neg (show ¬ (D.tracks L).gap (.inl i) from a)]
    cases b <;> exact congrArg Sum.inl e
  have e := D.axes₂.join (k := true) p ((D.axes₂.draw L true).port i b)
  rw [Track.join_port] at e ⊢
  by_cases a : (D.axes₂.draw L true).gap i
  · rw [if_pos a] at e
    rw [if_pos (show (D.tracks L).gap (.inr i) from a)]
    cases b <;> exact congrArg Sum.inr e
  rw [if_neg a] at e
  rw [if_neg (show ¬ (D.tracks L).gap (.inr i) from a)]
  cases b <;> exact congrArg Sum.inr e

end Diagram

end
end PolygonDissection.Research.RowGraph
