import PolygonDissection.Research.LeafTransport.Projection
import PolygonDissection.Research.LeafTransport.SlotWords
import PolygonDissection.Research.LeafTransport.LocalWalk
import PolygonDissection.LeafActualVD
import PolygonDissection.LeafVDComponent

/-! # Specialization to the two geometric true-edge systems
The owner, directed motion and corner occurrence are read from the very same slot. -/
namespace PolygonDissection.Research.LeafTransport.Actual
open ProblemStatement LeafTrueEdges LeafActualCongruence LeafActualPairing LeafGeometricPairing
open LeafPairTransport LeafSlotPairing LeafVertexProjection LeafActualVD AlternatingLeaf
noncomputable section

variable {A X Y : Type*} {Q R : A → Set Plane} (E : EdgeSystem Q X) (F : EdgeSystem R Y)
    (f : A → RigidMotion) (hf : ∀ i, (f i).toEquiv '' Q i = R i)

/-- The letter records which piece acted and which shore the departing slot occupied. -/
abbrev letter := ownerLetter f (fun d : Slot X Y => (label E F f d).1)
  (fun d => placement d.1)

theorem cross_position (d : Slot X Y) :
    letter E F f d (slotVertex E F d).2 = (slotVertex E F (Cs E F f hf d)).2 := by
  rw [slotVertex_label E F f d, slotVertex_label E F f (Cs E F f hf d),
    Cs_label, Cs_placement]
  cases h : placement d.1 <;> simp [letter, ownerLetter, endVertex, h]

theorem prefix_position (a : Slot X Y) (n : ℕ) :
    evalWord (letter E F f) (crossings (Cs E F f hf) (Is E F) a n) (slotVertex E F a).2 =
      (slotVertex E F (alt (Cs E F f hf) (Is E F) a n)).2 := by
  simpa using LeafTransport.prefix_position (Cs E F f hf) (Is E F)
    (fun d => (slotVertex E F d).2) (fun d => [d]) (letter E F f)
    (cross_position E F f hf) (fun d => congrArg Prod.snd (overlap_slot_vertex E F d)) a n

/-- Local geometric uniqueness of the exact opposite gives an involution on both endpoint bits. -/
theorem join_involutive
    (hu : ∀ a b c, opposite (p E F) (q E F) placement a b →
      opposite (p E F) (q E F) placement a c → b = c) : Function.Involutive (Is E F) := by
  have hI := overlap_involutive (p E F) (q E F) placement hu
  exact lift_involutive _ _ hI (exactReverse_invariant _ hI)

/-- A local pairing J on the free *slots* may act at a new owner. Only
point preservation is required for the word equation. Each block expands
back to the original geometric letters, including the source/target shore. -/
theorem eliminated_position [Finite X] [Finite Y]
    (hI : Function.Involutive (Is E F))
    (h : UniqueOther (Cs E F f hf) (Is E F))
    (J : Leaf (Is E F) → Leaf (Is E F)) (hJ : Function.Involutive J)
    (h₂ : UniqueOther (partner (Cs E F f hf) (Is E F) h) J)
    (join : ∀ x, (slotVertex E F (J x).val).2 = (slotVertex E F x.val).2) (a : Leaf J) :
    let c := Cs E F f hf
    let i := Is E F
    let m := partner c i h
    let inner := fun x : Leaf i => crossings c i x.val
      (hit c i (Cs_involutive E F f hf) hI x.val x.property)
    let t := hit m J (partner_involutive c i (Cs_involutive E F f hf) hI h) hJ a.val a.property
    evalWord (letter E F f) ((crossings m J a.val t).flatMap inner) (slotVertex E F a.val.val).2 =
      (slotVertex E F (partner m J h₂ a).val.val).2 :=
  eliminated_word _ _ (Cs_involutive E F f hf) hI h J hJ h₂ a (fun d => (slotVertex E F d).2)
    (letter E F f) (cross_position E F f hf)
    (fun d => congrArg Prod.snd (overlap_slot_vertex E F d)) join

/-- Project the actual first-hit route. The two shore tags exclude loops, and
the existing owner-sensitive join lemma excludes immediate return on an edge. -/
theorem corner_nonbacktracking [Finite X] [Finite Y]
    (hI : Function.Involutive (Is E F)) (a : Leaf (Is E F)) (k : ℕ)
    (hk : hit (Cs E F f hf) (Is E F) (Cs_involutive E F f hf) hI a.val a.property = 2*k+1) :
    CornerTree.Nonbacktracking
      (CornerTree.flagRoute (src E F f hf) (dst E F f hf) (vertex E F) (edge E F f)
        (Cs E F f hf) (Is E F) (C_ends E F f hf) (I_vertex E F) a.val (k+1)) := by
  apply CornerTree.firstHit_nonbacktracking _ _ _ _ _ _ _ _ _ hI _ _ (I_edge_ne E F f) a k hk
  · intro e h
    exact Bool.noConfusion (show false = true from congrArg (fun z : V E F => z.val.1) h)
  · exact fun d => Subtype.ext (Cs_label E F f hf d)

/-- For the actual flags, the projected first-hit itinerary is the unique
nonbacktracking walk between the first flag and its partner whenever their
corner component has rank zero. Other components may contain cycles. -/
theorem unique_corner_route [Finite X] [Finite Y]
    (hI : Function.Involutive (Is E F)) (a : Leaf (Is E F))
    (ht : LeafVDComponent.rank (src E F f hf) (dst E F f hf) (vertex E F a.val) = 0) :
    let c := Cs E F f hf
    let i := Is E F
    let t := hit c i (Cs_involutive E F f hf) hI a.val a.property
    let G := CornerTree.subdivision (src E F f hf) (dst E F f hf)
    ∃! w : G.Walk (.inl (vertex E F a.val)) (.inl (vertex E F (alt c i a.val t))),
      CornerTree.Nonbacktracking w := by
  dsimp only
  let t := hit (Cs E F f hf) (Is E F) (Cs_involutive E F f hf) hI a.val a.property
  let k := t/2
  have odd := (hit_spec (Cs E F f hf) (Is E F) (Cs_involutive E F f hf) hI a.val a.property).1
  change t % 2 = 1 at odd
  have eq : t = 2*k+1 := by dsimp [k]; omega
  let w := CornerTree.flagRoute (src E F f hf) (dst E F f hf) (vertex E F) (edge E F f)
    (Cs E F f hf) (Is E F) (C_ends E F f hf) (I_vertex E F) a.val (k+1)
  have dest : vertex E F (alt (Cs E F f hf) (Is E F) a.val (2*(0+(k+1)))) =
      vertex E F (alt (Cs E F f hf) (Is E F) a.val t) := by
    rw [Nat.zero_add,join_step,I_vertex,eq]
  have nb : CornerTree.Nonbacktracking (w.copy rfl (congrArg Sum.inl dest)) := by
    simpa only [CornerTree.Nonbacktracking, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.getVert_copy] using corner_nonbacktracking E F f hf hI a k eq
  refine ⟨_,nb,fun q hq => CornerTree.walk_unique_at_rank_zero _ _ _ ht .refl ?_ q _ hq nb⟩
  exact LeafVDComponent.slot_reach_mem _ _ _ _ _ _ _ (C_ends E F f hf)
    (I_vertex E F) .refl (reach_alt _ _ a.val t)

end
end PolygonDissection.Research.LeafTransport.Actual
