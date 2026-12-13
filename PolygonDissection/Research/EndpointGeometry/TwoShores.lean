import PolygonDissection.Research.EndpointGeometry.Join
import PolygonDissection.Research.LeafTransport.Actual

/-! # The local geometric pairing on the very same slots as the fixed motions -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement LeafRawPlacement LeafActualCongruence LeafRealPieces LeafCornerOccurrences
open LeafActualPairing LeafGeometricPairing LeafTrueEdges LeafPairTransport LeafSlotPairing
open LeafVertexProjection LeafActualVD
noncomputable section
variable {A : Type*} [Fintype A] {Q R : Option A → Set Plane}
variable (w : Raw Q) (v : Raw R) (hw : RayUnique w) (hv : RayUnique v)
abbrev Piece (t : Raw Q) := RealEdges t.edges Option.some
abbrev system (t : Raw Q) := piecesOnly t.edges
local notation "T" => system w
local notation "S" => system v

def realEdge {x : Corner w.data} (hr : w.edges.owner x ≠ none) : Piece w :=
  ⟨x,by cases he : w.edges.owner x with
        | none => exact (hr he).elim
        | some i => exact ⟨i,rfl⟩⟩

theorem real_ne (x : Piece w) : w.edges.owner x.val ≠ none := by
  obtain ⟨i,hi⟩ := x.property
  rw [hi]; simp

abbrev Unpaired (x : Piece w) := ¬∃ y : Piece w, reverseEnds w x.val y.val

private def pack (x : Piece w) (b : Bool) (hx : Unpaired w x) : Free w :=
  ⟨(x.val,b),real_ne w x,fun ⟨_,_,hy,e⟩ => hx ⟨realEdge w hy,e⟩⟩

private theorem unpack (d : Free w) : Unpaired w (realEdge w d.property.1) := by
  rintro ⟨y,he⟩
  exact d.property.2 ⟨d.property.1,y.val,real_ne w y,he⟩

include hw in
theorem opposite_unique_at {x y z : Piece w} (e : reverseEnds w x.val y.val)
    (f : reverseEnds w x.val z.val) : y = z := by
  have eq := (fullJoin_exact w hw e false).symm.trans (fullJoin_exact w hw f false)
  exact Subtype.ext (congrArg Prod.fst eq)

abbrev Opp := opposite (p T S) (q T S) placement

include hw hv in
theorem opposite_unique (a b c : Piece w ⊕ Piece v) (hab : Opp w v a b) (hac : Opp w v a c) : b = c := by
  cases a <;> cases b <;> cases c <;>
    simp only [Opp,opposite,placement,p,q,starts,Bool.false_eq_true,Bool.true_eq_false,
      true_and,false_and] at hab hac
  all_goals first | contradiction | exact congrArg Sum.inl (opposite_unique_at w hw hab hac)
                  | exact congrArg Sum.inr (opposite_unique_at v hv hab hac)

private theorem no_opp_left (x : Piece w) :
    (¬∃ y, Opp w v (.inl x) y) ↔ Unpaired w x := by
  apply not_congr
  constructor
  · rintro ⟨y|y,h⟩
    · exact ⟨y,h.2⟩
    · exact Bool.noConfusion h.1
  · rintro ⟨y,h⟩; exact ⟨.inl y,rfl,h⟩

private theorem no_opp_right (x : Piece v) :
    (¬∃ y, Opp w v (.inr x) y) ↔ Unpaired v x := by
  apply not_congr
  constructor
  · rintro ⟨y|y,h⟩
    · exact Bool.noConfusion h.1
    · exact ⟨y,h.2⟩
  · rintro ⟨y,h⟩; exact ⟨.inr y,rfl,h⟩

include hw hv in
private theorem raw_fixed (x : Piece w ⊕ Piece v) (b : Bool) :
    Is T S (x,b) = (x,b) ↔ ¬∃ y, Opp w v x y :=
  (exactLift_fixed _ _).trans (overlap_fixed_iff _ _ _
    (fun a => by cases a with
                 | inl x => exact ((system w).edge x).1
                 | inr x => exact ((system v).edge x).1) (opposite_unique w v hw hv) x)

/-- No independent numbering of free flags; forget only the proof of eligibility. -/
def unpackShores : Leaf (Is T S) ≃ Free w ⊕ Free v where
  toFun
    | ⟨(.inl x,b),fx⟩ => .inl (pack w x b ((no_opp_left w v x).mp ((raw_fixed w v hw hv _ b).mp fx)))
    | ⟨(.inr x,b),fx⟩ => .inr (pack v x b ((no_opp_right w v x).mp ((raw_fixed w v hw hv _ b).mp fx)))
  invFun
    | .inl d => ⟨(.inl (realEdge w d.property.1),d.val.2),
        (raw_fixed w v hw hv _ _).mpr ((no_opp_left w v _).mpr (unpack w d))⟩
    | .inr d => ⟨(.inr (realEdge v d.property.1),d.val.2),
        (raw_fixed w v hw hv _ _).mpr ((no_opp_right w v _).mpr (unpack v d))⟩
  left_inv := by rintro ⟨⟨x|x,b⟩,h⟩ <;> rfl
  right_inv := by rintro (x|x) <;> rfl

local notation "U" => unpackShores w v hw hv

def J (d : Leaf (Is T S)) := (unpackShores w v hw hv).symm ((U d).map (localJoin w hw) (localJoin v hv))

theorem J_involutive : Function.Involutive (J w v hw hv) := by
  intro d; apply (unpackShores w v hw hv).injective
  simp only [J,Equiv.apply_symm_apply]
  cases U d <;> simp [join_twice _ _ _]

theorem J_vertex (d : Leaf (Is T S)) :
    slotVertex T S (J w v hw hv d).val = slotVertex T S d.val := by
  obtain ⟨x|x,rfl⟩ := (unpackShores w v hw hv).symm.surjective d
  · simpa only [J,Equiv.apply_symm_apply] using congrArg (fun p : Plane => (false,p)) (join_point w hw x)
  · simpa only [J,Equiv.apply_symm_apply] using congrArg (fun p : Plane => (true,p)) (join_point v hv x)

abbrev pieceOwner (d : Leaf (Is T S)) : A := Sum.elim (system w).owner (system v).owner d.val.1

theorem J_owner (d : Leaf (Is T S)) (hn : J w v hw hv d ≠ d) :
    pieceOwner w v (J w v hw hv d) ≠ pieceOwner w v d := by
  obtain ⟨x|x,rfl⟩ := (unpackShores w v hw hv).symm.surjective d
  · simp only [J, Equiv.apply_symm_apply] at hn ⊢
    intro eq
    apply join_owner w hw x (fun e => hn (by rw [Sum.map_inl,e]))
    exact (realOwner_spec w.edges Option.some _).trans
      ((congrArg Option.some eq).trans (realOwner_spec w.edges Option.some _).symm)
  · simp only [J, Equiv.apply_symm_apply] at hn ⊢
    intro eq
    apply join_owner v hv x (fun e => hn (by rw [Sum.map_inr,e]))
    exact (realOwner_spec v.edges Option.some _).trans
      ((congrArg Option.some eq).trans (realOwner_spec v.edges Option.some _).symm)

end
end PolygonDissection.Research.EndpointGeometry
