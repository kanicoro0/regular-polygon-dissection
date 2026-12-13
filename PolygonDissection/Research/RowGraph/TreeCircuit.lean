import PolygonDissection.Research.RowGraph.SectorCycle
import PolygonDissection.LeafRibbonColors

/-! # A single local circuit in each actual vertex tree

Fill the two fixed ports at each original corner. Extend colours of
free ports through exact pairs, keeping the owner and the endpoint bit.
There is only one colour on any tree component. We use the universal
property of the quotient by the three kinds of links.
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
open LeafRibbonColors LeafVDComponent

theorem own_edge {d e : D.Slots} (site : D.vertex d = D.vertex e)
    (own : (D.edge d).val.1 = (D.edge e).val.1) : D.edge d = D.edge e := by
  have point : slotVertex D.T D.S d = slotVertex D.T D.S e := congrArg Subtype.val site
  have side : LeafGeometricPairing.placement d.1 = LeafGeometricPairing.placement e.1 :=
    congrArg Prod.fst point
  rw [slotVertex_label _ _ f,slotVertex_label _ _ f,side] at point
  change endVertex f (D.edge d).val _ = endVertex f (D.edge e).val _ at point
  apply Subtype.ext
  refine Prod.ext own ?_
  cases h : LeafGeometricPairing.placement e.1
  · rw [h] at point
    have p := congrArg Prod.snd point
    exact p
  rw [h] at point
  have hpos : (f (D.edge d).val.1).toEquiv (D.edge d).val.2 =
      (f (D.edge e).val.1).toEquiv (D.edge e).val.2 := congrArg Prod.snd point
  rw [own] at hpos
  exact (f _).toEquiv.injective hpos

theorem true_reverse {i j} (e : Opp D.t D.s i j) (b : Bool) :
    D.coincident (i,b) = (j,!b) := by
  have eq : D.cutEdge i = j := overlap_of_opposite _ _ _
    (EndpointGeometry.opposite_unique _ _ D.ht D.hs) e
  have hn : i ≠ j := opposite_ne _ _ _ (fun a => by
    cases a with
    | inl x => exact (D.T.edge x).1
    | inr x => exact (D.S.edge x).1) e
  change lift D.cutEdge (exactReverse D.cutEdge) (i,b) = _
  cases b <;> simp [lift,exactReverse,eq,Ne.symm hn]

variable {B : Type*} (g : D.Slots → B)
variable (pairs : ∀ d, g (D.coincident d) = g d)
variable (turn : ∀ a : D.Ports, g (D.localLink a).val = g a.val)
variable (caps : ∀ a b : D.Ports, D.localLink a = a → D.localLink b = b →
    D.vertex a.val = D.vertex b.val → g a.val = g b.val)

include pairs turn caps in
private theorem shore_constant {R : Option K → Set Plane} (w : Raw R) (h : RayUnique w)
    (ι : Piece w → Piece D.t ⊕ Piece D.s) (β : Bool)
    (pack : Free w → D.Ports)
    (project : ∀ a, (pack a).val = (ι (realFree w a).1,a.val.2))
    (local_eq : ∀ a, D.localLink (pack a) = pack (localJoin w h a))
    (opp : ∀ a b, reverseEnds w a.val b.val → Opp D.t D.s (ι a) (ι b))
    (own : ∀ (a : Piece w) b, w.edges.owner a.val = some (D.edge (ι a,b)).val.1)
    (pos : ∀ (a : Piece w) b, (D.vertex (ι a,b)).val = (β,foot w (a.val,b)))
    (x y : RealFlag w)
    (hy : D.vertex (ι y.1,y.2) = D.vertex (ι x.1,x.2))
    (unique : ∀ e, D.vertex e = D.vertex (ι x.1,x.2) → SplitAt D.vertex D.edge g e →
      D.edge e = D.edge (ι x.1,x.2)) : g (ι y.1,y.2) = g (ι x.1,x.2) := by
  let up (a : RealFlag w) : D.Slots := (ι a.1,a.2)
  have packed (a) : up (realFree w a) = (pack a).val := (project a).symm
  have loc (a : RealFlag w) : (D.vertex (up a)).val = (β,foot w (rawFlag w a)) := pos _ _
  have same_site {a b} (eq : foot w (rawFlag w a) = foot w (rawFlag w b)) :
      D.vertex (up a) = D.vertex (up b) := Subtype.ext (by rw [loc,loc,eq])
  have at_y : foot w (rawFlag w y) = foot w (rawFlag w x) :=
    congrArg Prod.snd ((loc y).symm.trans ((congrArg Subtype.val hy).trans (loc x)))
  refine real_fan_constant w h (g ∘ up) ?_ ?_ ?_ (k := some (D.edge (up x)).val.1) ?_ at_y rfl
  · intro a b r i
    exact ((pairs _).symm.trans (congrArg g (D.true_reverse (opp a b r) i)))
  · intro a
    simp only [Function.comp_apply,packed,← local_eq,turn]
  · intro a b fa fb e
    have s := same_site (a := realFree w a) (b := realFree w b) e
    simp only [Function.comp_apply,packed] at s ⊢
    exact caps _ _ (by rw [local_eq,fa]) (by rw [local_eq,fb]) s
  intro a b ha hb eq ne
  have own' (d : RealFlag w) : w.edges.owner d.1.val = some (D.edge (up d)).val.1 := own _ _
  rw [own',own'] at eq
  have sa := same_site ha
  have sb := same_site hb
  have edge := D.own_edge (sb.trans sa.symm) (Option.some.inj eq.symm)
  have e := unique (up a) sa ⟨up b,sb.trans sa.symm,edge,Ne.symm ne⟩
  rw [own',e]

include pairs turn caps in
theorem physical_rule : FanRule D.vertex D.edge g := by
  let u := unpackShores D.t D.s D.ht D.hs
  have link (a) : D.localLink (u.symm a) =
      u.symm (a.map (localJoin D.t D.ht) (localJoin D.s D.hs)) := by
    change u.symm ((u (u.symm a)).map _ _) = _
    rw [u.apply_symm_apply]
  rintro ⟨x|x,b⟩ unique ⟨y|y,c⟩ same
  · exact D.shore_constant g pairs turn caps D.t D.ht Sum.inl false
      (fun a => u.symm (.inl a)) (fun _ => rfl) (fun a => link (.inl a))
      (fun _ _ h => ⟨rfl,h⟩) (fun a _ => realOwner_spec D.t.edges Option.some a)
      (fun _ _ => rfl) (x,b) (y,c) same unique
  · exact Bool.noConfusion (show true = false from congrArg D.side same)
  · exact Bool.noConfusion (show false = true from congrArg D.side same)
  exact D.shore_constant g pairs turn caps D.s D.hs Sum.inr true
    (fun a => u.symm (.inr a)) (fun _ => rfl) (fun a => link (.inr a))
    (fun _ _ h => ⟨rfl,h⟩) (fun a _ => realOwner_spec D.s.edges Option.some a)
    (fun _ _ => rfl) (x,b) (y,c) same unique

theorem edge_onto : Function.Surjective D.edge := by
  rintro ⟨_,d,rfl⟩
  exact ⟨d,rfl⟩

theorem edge_ne (e : D.E) : D.source e ≠ D.target e :=
  fun t => Bool.noConfusion (show false = true from congrArg D.side t)

include pairs turn caps in
/-- At an actual vertex tree the completed fan has just one circuit,
including the flags of the cancelled pairs. -/
theorem tree_flags (iso : ∀ d, g (D.congruent d) = g d)
    {r : D.V} (tree : rank D.source D.target r = 0)
    {x y : D.Slots} (hx : Connected D.source D.target r (D.vertex x))
    (hy : Connected D.source D.target r (D.vertex y)) : g x = g y :=
  tree_constant D.source D.target D.vertex D.edge D.congruent D.edge_onto
    (C_ends _ _ _ D.move) (fun d => Subtype.ext (Cs_label _ _ _ D.move d))
    D.edge_ne g iso (D.physical_rule g pairs turn caps) tree hx hy

/-- Any colouring respecting the path pairing, local joins and caps
is constant at all free ports over a tree in the vertex diagram. -/
theorem tree_monochrome (col : D.Ports → B)
    (pair : ∀ a, col (D.matePort a) = col a)
    (link : ∀ a, col (D.localLink a) = col a)
    (fixed : ∀ a b, D.localLink a = a → D.localLink b = b →
      D.vertex a.val = D.vertex b.val → col a = col b)
    {r : D.V} (tree : rank D.source D.target r = 0)
    {x y : D.Ports} (hx : Connected D.source D.target r (D.vertex x.val))
    (hy : Connected D.source D.target r (D.vertex y.val)) : col x = col y := by
  let G := paint D.congruent D.coincident col (col x)
  have atPort (a : D.Ports) : G a.val = col a :=
    at_leaf_of_reach _ _ D.congruent_inv D.coincident_inv D.unique col _ pair _ a .refl
  have inv {d e} (r : Reach D.congruent D.coincident d e) : G d = G e :=
    LeafRibbonColors.invariant _ _ D.congruent_inv D.coincident_inv D.unique col _ pair r
  rw [← atPort x,← atPort y]
  refine D.tree_flags G (fun d => (inv (.single (.inr rfl))).symm) ?_ ?_
    (fun d => (inv (.single (.inl rfl))).symm) tree hx hy
  · intro a
    rw [atPort,atPort,link]
  intro a b ha hb eq
  rw [atPort,atPort,fixed _ _ ha hb eq]

end Diagram

end
end PolygonDissection.Research.RowGraph
