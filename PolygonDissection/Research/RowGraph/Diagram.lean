import PolygonDissection.Research.RowGraph.CornerMotion
import PolygonDissection.Research.RowGraph.VertexCount
import PolygonDissection.Research.RowGraph.Angle

/-! # One pair of actual placements for both graphs

The vertices and edges here are literally those of `LeafActualVD`.
An edge has a piece owner, even when its two physical endpoints
coincide with those of another edge.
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

/-- Stores a pair of subdivisions of the given tilings, with the original
isometries. No information about rows, trees or budgets is requested. -/
structure Diagram {K : Type*} [Fintype K] (H G : Set Plane) (P Q : K → Set Plane)
    (f : K → RigidMotion) where
  left : Tiling H P
  right : Tiling G Q
  move : ∀ i, (f i).toEquiv '' P i = Q i
  t : Raw (withExterior H P)
  s : Raw (withExterior G Q)
  count₁ : Tiling.Surplus t
  count₂ : Tiling.Surplus s

theorem Tiling.mass_sum_reindex {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
    (w : Raw (withExterior H P)) {X : Type*} [Fintype X] (g : X ≃ IntrinsicCorner P)
    (p : Plane) (a : X → ℝ) (W : X → Prop) [DecidablePred W]
    (ok : ∀ i, a i = rawAngle w.data (LeafRealAngleFiber.raw w.data w.cornerEquivalence
      (g i)).val / Real.pi) (test : ∀ i, W i ↔ (g i).val.2 = p) :
    (∑ i, if W i then a i else 0) = mass w p := by
  letI : Fintype (IntrinsicCorner P) := Fintype.ofEquiv X g
  letI : Fintype (RealCorner (Q := withExterior H P)) := ‹Fintype (IntrinsicCorner P)›
  let h (d : Occurrence w.n w.s) := rawAngle w.data d / Real.pi
  have eq := sum_at_point w.data w.cornerEquivalence w.corner_coordinates p h
  refine Eq.trans ?_ (eq.trans ?_)
  · apply Fintype.sum_equiv g
    intro i
    simp only [test,ok,h]
  rw [mass,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (· / Real.pi) (angle_on_fiber w.data p i)

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

theorem of_tilings (B : Tiling H P) (C : Tiling G Q)
    (hf : ∀ i, (f i).toEquiv '' P i = Q i) : Nonempty (Diagram H G P Q f) := by
  obtain ⟨t,ht⟩ := B.with_surplus
  obtain ⟨s,hs⟩ := C.with_surplus
  exact ⟨⟨B,C,hf,t,s,ht,hs⟩⟩

abbrev T := system D.t
abbrev S := system D.s
abbrev V := LeafActualVD.V D.T D.S
abbrev E := LeafActualVD.Edge D.T D.S f
abbrev source := LeafActualVD.src D.T D.S f D.move
abbrev target := LeafActualVD.dst D.T D.S f D.move
abbrev Slots := LeafActualVD.Slot (Piece D.t) (Piece D.s)
abbrev vertex := LeafActualVD.vertex D.T D.S
abbrev edge := LeafActualVD.edge D.T D.S f
abbrev side (x : D.V) := x.val.1
abbrev point (x : D.V) := x.val.2
abbrev ht := D.left.rays D.t
abbrev hs := D.right.rays D.s

scoped instance verticesFinite : Fintype D.V := Fintype.ofFinite _
scoped instance edgesFinite : Fintype D.E := Fintype.ofFinite _

/-- The piece owning this pair of congruent corners, on either shore. -/
def owner (e : D.E) : K := e.val.1

def leftCorner := Tcorner D.T D.S f D.move D.t.piece_start
def rightCorner := Scorner D.T D.S f D.move D.t.piece_start

theorem src_value (e : D.E) : (D.source e).val = (false,(D.leftCorner e).val.2) := rfl
theorem dst_value (e : D.E) : (D.target e).val = (true,(D.rightCorner e).val.2) := rfl

theorem present (x : D.V) :
    if D.side x then Tiling.Active D.s (D.point x) else Tiling.Active D.t (D.point x) := by
  obtain ⟨_,⟨⟨a,b⟩,rfl⟩⟩ := x
  cases a with
  | inl a =>
    cases b
    · exact Tiling.active_start D.t a
    · exact Tiling.active_end D.t a
  | inr a =>
    cases b
    · exact Tiling.active_start D.s a
    · exact Tiling.active_end D.s a

theorem active₁ (x : D.V) (e : D.side x = false) : Tiling.Active D.t (D.point x) := by
  simpa only [e,Bool.false_eq_true,if_false] using D.present x

theorem active₂ (x : D.V) (e : D.side x = true) : Tiling.Active D.s (D.point x) := by
  simpa only [e,if_true] using D.present x

theorem exists₁ {p : Plane} (a : Tiling.Active D.t p) : ∃ x : D.V, x.val = (false,p) := by
  obtain ⟨i,hp⟩ := (Tiling.active_piece D.t).mp a
  obtain ⟨d,_,hd⟩ := D.t.piece_start i _ hp
  exact ⟨D.vertex (.inl d,false),Prod.ext rfl hd⟩

theorem exists₂ {p : Plane} (a : Tiling.Active D.s p) : ∃ x : D.V, x.val = (true,p) := by
  obtain ⟨i,hp⟩ := (Tiling.active_piece D.s).mp a
  obtain ⟨d,_,hd⟩ := D.s.piece_start i _ hp
  exact ⟨D.vertex (.inr d,false),Prod.ext rfl hd⟩

def leftSet := Finset.univ.filter fun x : D.V =>
  D.side x = false ∧ D.point x ∈ Tiling.corners D.t

def rightSet := Finset.univ.filter fun x : D.V =>
  D.side x = true ∧ D.point x ∈ Tiling.corners D.s

theorem mem_left (x : D.V) :
    x ∈ D.leftSet ↔ D.side x = false ∧ D.point x ∈ Tiling.corners D.t := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
theorem mem_right (x : D.V) :
    x ∈ D.rightSet ↔ D.side x = true ∧ D.point x ∈ Tiling.corners D.s := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

def angle (e : D.E) :=
  rawAngle D.t.data (LeafRealAngleFiber.raw D.t.data D.t.cornerEquivalence (D.leftCorner e)).val /
    Real.pi

theorem angle_pos (e : D.E) : 0 < D.angle e :=
  div_pos (D.left.positive D.t _ ⟨_,rfl⟩)
    Real.pi_pos

theorem genuine (e : D.E) : D.angle e ≠ 1 ∧ D.angle e ≠ 2 := by
  let i := LeafRealAngleFiber.raw D.t.data D.t.cornerEquivalence (D.leftCorner e)
  change rawAngle D.t.data i.val / Real.pi ≠ 1 ∧ rawAngle D.t.data i.val / Real.pi ≠ 2
  constructor
  · rw [Ne,div_eq_iff Real.pi_ne_zero,one_mul]
    exact (LeafAngleSupply.true_iff D.t.data D.t.vertices D.t.size D.t.distinct D.t.boundary
      D.t.intersections D.t.exactParams D.t.vertex_mem i.val).mp i.property
  rw [Ne,div_eq_iff Real.pi_ne_zero,rawAngle_turn]
  exact (DirectedAngle.turn_range _ _).2.ne

theorem angle_right (e : D.E) : D.angle e =
    rawAngle D.s.data (LeafRealAngleFiber.raw D.s.data D.s.cornerEquivalence
      (D.rightCorner e)).val / Real.pi := by
  obtain ⟨x,h⟩ := raw_coordinates _ _ D.t.corner_coordinates (D.leftCorner e)
  obtain ⟨y,k⟩ := raw_coordinates _ _ D.s.corner_coordinates (D.rightCorner e)
  apply congrArg (· / Real.pi)
  apply angle_image D.t D.s (f e.val.1)
  · exact (congrArg (fun i => (f e.val.1).toEquiv '' withExterior H P i) x).trans
      ((D.move _).trans (congrArg (withExterior G Q) y.symm))
  exact (congrArg (f e.val.1).toEquiv h).trans k.symm

theorem source_iff (x : D.V) (b : D.side x = false) (e : D.E) :
    incident D.source D.target x e ↔ (D.leftCorner e).val.2 = D.point x := by
  have ne : D.target e ≠ x := fun eq => Bool.noConfusion
    ((show true = D.side x from congrArg D.side eq).trans b)
  exact ⟨fun g => congrArg D.point (g.resolve_right ne),
    fun h => .inl (Subtype.ext (Prod.ext b.symm h))⟩

theorem target_iff (x : D.V) (b : D.side x = true) (e : D.E) :
    incident D.source D.target x e ↔ (D.rightCorner e).val.2 = D.point x := by
  have ne : D.source e ≠ x := fun eq => Bool.noConfusion
    ((show false = D.side x from congrArg D.side eq).trans b)
  exact ⟨fun g => congrArg D.point (g.resolve_left ne),
    fun h => .inr (Subtype.ext (Prod.ext b.symm h))⟩

theorem mass₁ (x : D.V) (b : D.side x = false) :
    angleSum D.source D.target D.angle x = Tiling.mass D.t (D.point x) :=
  Tiling.mass_sum_reindex D.t D.leftCorner _ _ (incident D.source D.target x)
    (fun _ => rfl) (D.source_iff x b)

theorem mass₂ (x : D.V) (b : D.side x = true) :
    angleSum D.source D.target D.angle x = Tiling.mass D.s (D.point x) :=
  Tiling.mass_sum_reindex D.s D.rightCorner _ _ (incident D.source D.target x)
    D.angle_right (D.target_iff x b)

/-- Measured exterior turn in units of π, only used on host corners. -/
def turn (x : D.V) :=
  1 - if D.side x then Tiling.mass D.s (D.point x) else Tiling.mass D.t (D.point x)

theorem total (x : D.V) : angleSum D.source D.target D.angle x = 1 - D.turn x := by
  rw [turn,sub_sub_cancel]
  split
  · exact D.mass₂ _ ‹_›
  exact D.mass₁ _ (Bool.eq_false_iff.mpr ‹_›)

theorem bipartite : BipartiteAngles D.source D.target D.angle D.side D.leftSet D.rightSet D.turn where
  srcSide _ := rfl
  dstSide _ := rfl
  left x h := ((D.mem_left x).mp h).1
  right x h := ((D.mem_right x).mp h).1
  positive := D.angle_pos
  convex x cx := by
    rw [D.mem_left,D.mem_right] at cx
    rw [turn]
    rcases cx with ⟨b,hp⟩|⟨b,hp⟩
    · rw [if_neg (by rw [b]; decide)]
      obtain ⟨a,c⟩ := D.left.corner_mass D.t hp
      exact ⟨sub_nonneg.mpr c.le,sub_lt_self _ a⟩
    rw [if_pos b]
    obtain ⟨a,c⟩ := D.right.corner_mass D.s hp
    exact ⟨sub_nonneg.mpr c.le,sub_lt_self _ a⟩
  corner x _ := D.total x
  other x nl nr := by
    cases b : D.side x
    · rw [D.mass₁ x b]
      rcases D.left.mass_off D.t (D.active₁ x b)
        (fun a => nl ((D.mem_left x).mpr ⟨b,a⟩)) with ⟨_,hh⟩|⟨_,_,_,hh⟩
      · exact .inr hh
      exact .inl hh
    rw [D.mass₂ x b]
    rcases D.right.mass_off D.s (D.active₂ x b)
      (fun a => nr ((D.mem_right x).mpr ⟨b,a⟩)) with ⟨_,hh⟩|⟨_,_,_,hh⟩
    · exact .inr hh
    exact .inl hh

abbrev marks := CornerDeletion.marks D.source D.target D.leftSet D.rightSet D.angle

theorem mem_marks (x : D.V) :
    x ∈ D.marks ↔ x ∉ D.leftSet ∧ x ∉ D.rightSet ∧ angleSum D.source D.target D.angle x = 1 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

theorem mark₁ (x : D.V) (b : D.side x = false) :
    x ∈ D.marks ↔ Tiling.Mark D.t (D.point x) := by
  rw [D.mem_marks,D.mem_left,D.mem_right,D.mass₁ x b]
  simp only [b,Bool.false_eq_true,true_and,false_and,not_false_eq_true,Tiling.Mark,D.active₁ x b]

theorem mark₂ (x : D.V) (b : D.side x = true) :
    x ∈ D.marks ↔ Tiling.Mark D.s (D.point x) := by
  rw [D.mem_marks,D.mem_left,D.mem_right,D.mass₂ x b]
  simp only [b,Bool.true_eq_false,true_and,false_and,not_false_eq_true,Tiling.Mark,D.active₂ x b]

end Diagram

end
end PolygonDissection.Research.RowGraph
