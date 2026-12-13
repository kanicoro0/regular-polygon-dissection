import PolygonDissection.Research.RowGraph.Straight
import PolygonDissection.Research.RowGraph.Motion
import PolygonDissection.Research.RowGraph.SideTrace

/-! # Rigid transport of angles via the two true edges

Interior angles can be reflex. A motion of a single face gives a
correspondence of **ordered** neighbouring true corners, reversing
the pair exactly when the linear part reverses orientation.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry LeafAngleSupply
open LeafTrueRuns LeafActualCongruence LeafTrueEdges LeafRigidOrientation Aligned
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q)
local notation "D" => w.data
local notation "X" => Corner w.data

theorem chord_angle (i : X) :
    rawAngle D (truePerm D i).val =
      DirectedAngle.turn (vector (w.edges.q i) (w.edges.q (truePerm D i)))
        (vector (w.edges.q i) (w.edges.p i)) := by
  change _ = DirectedAngle.turn (vector (w.edges.p (truePerm D i)) _) _
  have arg : (vector (w.edges.q i) (w.edges.p i)).arg = (ray D (germ w (i,true))).arg :=
    germ_ray w (i,true)
  unfold rawAngle sectorAngle DirectedAngle.turn
  rw [first_ray w (truePerm D i),arg]
  rfl


/-- The remote endpoints of the two sides incident to a true corner. -/
def previous (i : X) := w.edges.p ((truePerm D).symm i)

theorem turn_at (i : X) : rawAngle D i.val =
    DirectedAngle.turn (vector (w.edges.p i) (w.edges.q i))
      (vector (w.edges.p i) (previous w i)) := by
  obtain ⟨x,rfl⟩ := (truePerm D).surjective i
  rw [previous,Equiv.symm_apply_apply,chord_angle]
  rfl

theorem previous_ne (i : X) : w.edges.p i ≠ previous w i := by
  obtain ⟨x,rfl⟩ := (truePerm D).surjective i
  rw [previous,Equiv.symm_apply_apply]
  exact (w.edges.edge x).1.symm

/-- Locate an edge by either of its ends on a specified face. -/
theorem outgoing {i j : X} (own : w.edges.owner j = w.edges.owner i) (z : w.edges.p j = w.edges.p i) :
    w.edges.q j = w.edges.q i :=
  congrArg w.edges.q (Subtype.ext (LeafRawBridge.raw_owner_start_injective D _ _ own z))

theorem incoming {i j : X} (own : w.edges.owner j = w.edges.owner i) (z : w.edges.q j = w.edges.p i) :
    w.edges.p j = previous w i := by
  have e : truePerm D j = i := Subtype.ext
    (LeafRawBridge.raw_owner_start_injective D _ _ ((nextTrue_owner _ _).trans own) z)
  rw [previous,← e,Equiv.symm_apply_apply]

open Secant CellOrientation GeometricSubdivision

/-- The midpoint sample stored on the first cell fixes the inside of the
whole true edge, even at a subdivision vertex of another face. -/
theorem true_left (x : X) (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    SideAt (Q (w.edges.owner x)) (w.edges.p x) (w.edges.q x)
      (edgePoint (w.edges.p x) (w.edges.q x) t) true := by
  have e := w.edges.edge x
  obtain ⟨k,hk,x₁,x₂,_,_⟩ := LeafTrueRunSegments.trueRun_chord D w.vertices w.size
    w.distinct w.boundary w.intersections w.exactParams w.vertex_mem _ (trueRun_spec D x).1 rfl
  let u := min 1 k / 2
  have pos : 0 < u := half_pos (lt_min one_pos hk)
  have small : u < 1 := (half_lt_self (lt_min one_pos hk)).trans_le (min_le_left _ _)
  have short : u < k := (half_lt_self (lt_min one_pos hk)).trans_le (min_le_right _ _)
  refine along_segment e.1 e.2.2.2.1 e.2.2.2.2
    (inside_point _ (div_pos pos hk) ((div_lt_one hk).mpr short)) ?_ _ (inside_point _ lo hi)
  change SideAt _ (w.data.start x.val) (w.data.start (nextTrue D x).val)
    (edgePoint (w.data.start x.val) (w.data.start (nextTrue D x).val) _) _
  rw [nextTrue_point]
  have eq : edgePoint (w.data.start x.val) (w.data.finish (trueLast D x)) (u/k) =
      edgePoint (w.data.start x.val) (w.data.finish x.val) u := by
    apply Prod.ext <;> dsimp [edgePoint] <;> simp only [x₁,x₂] <;> field_simp <;> ring
  rw [eq]
  exact sideAt_scale _ _ _ _ _ k hk x₁ x₂ _ (cell_left D w.vertices w.size w.distinct
    w.boundary w.intersections w.exactParams w.vertex_mem x.val u pos small)

variable {R : Option K → Set Plane} (s : Raw R)

theorem oriented_image (g : RigidMotion) (x : X) (y : Corner s.data)
    (move : g.toEquiv '' Q (w.edges.owner x) = R (s.edges.owner y))
    (e : sameEnds (g.toEquiv (w.edges.p x)) (g.toEquiv (w.edges.q x))
      (s.edges.p y) (s.edges.q y)) :
    (s.edges.p y,s.edges.q y) = if orientation g = 1
      then (g.toEquiv (w.edges.p x),g.toEquiv (w.edges.q x))
      else (g.toEquiv (w.edges.q x),g.toEquiv (w.edges.p x)) := by
  have h := sideAt_image g _ _ _ _ (true_left w x (1/2) (by norm_num) (by norm_num))
  rw [move,← LeafRawBridge.mix_eq_edgePoint,ProblemNormalization.rigid_preserves_mix,
    LeafRawBridge.mix_eq_edgePoint] at h
  have k := true_left s y (1/2) (by norm_num) (by norm_num)
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at h ⊢
    rw [if_pos (of_decide_eq_true (sideAt_unique _ _ _ _ (s.edges.edge y).1 _ _ h k))]
  rw [a,b] at h ⊢
  have rev := sideAt_reverse _ _ _ _ true k
  rw [show edgePoint (s.edges.p y) (s.edges.q y) (1/2) =
    edgePoint (s.edges.q y) (s.edges.p y) (1/2) by ext <;> simp [edgePoint] <;> ring] at rev
  rw [if_neg (of_decide_eq_false (sideAt_unique _ _ _ _ (s.edges.edge y).1.symm _ _ h rev))]

theorem mapped_edge (g : RigidMotion) (u : X) (z : Option K)
    (e : g.toEquiv '' Q (w.edges.owner u) = R z) :
    ∃ v, s.edges.owner v = z ∧
      (s.edges.p v,s.edges.q v) = if orientation g = 1
        then (g.toEquiv (w.edges.p u),g.toEquiv (w.edges.q u))
        else (g.toEquiv (w.edges.q u),g.toEquiv (w.edges.p u)) := by
  have t := (trueEdge_image_iff g _ _ _).mpr (w.edges.edge u)
  rw [e] at t
  obtain ⟨v,o,h⟩ := s.edges.covers _ _ _ t
  refine ⟨v,o,?_⟩
  exact oriented_image w s g u v (e.trans (congrArg R o.symm))
    (sameEnds_symm h)

/-- The two neighbours, not just their distances or their cosine.
Only the face containing this corner has to move. -/
theorem neighbor_image (g : RigidMotion) (a : X) (b : Corner s.data)
    (e : g.toEquiv '' Q (w.edges.owner a) = R (s.edges.owner b))
    (z : g.toEquiv (w.edges.p a) = s.edges.p b) :
    (s.edges.q b,previous s b) = if orientation g = 1
      then (g.toEquiv (w.edges.q a),g.toEquiv (previous w a))
      else (g.toEquiv (previous w a),g.toEquiv (w.edges.q a)) := by
  let d := (truePerm D).symm a
  have eq : w.edges.q d = w.edges.p a :=
    congrArg w.edges.p ((truePerm D).apply_symm_apply a)
  have od : w.edges.owner d = w.edges.owner a := (nextTrue_owner D d).symm.trans
    (congrArg w.edges.owner ((truePerm D).apply_symm_apply a))
  obtain ⟨i,oi,u⟩ := mapped_edge w s g a _ e
  obtain ⟨j,oj,v⟩ := mapped_edge w s g d (s.edges.owner b) (by rw [od]; exact e)
  rw [eq,z] at v
  rw [z] at u
  by_cases h : orientation g = 1
  · rw [if_pos h] at u v ⊢
    exact Prod.ext ((outgoing s oi (congrArg Prod.fst u)).symm.trans (congrArg Prod.snd u))
      ((incoming s oj (congrArg Prod.snd v)).symm.trans (congrArg Prod.fst v))
  rw [if_neg h] at u v ⊢
  exact Prod.ext ((outgoing s oj (congrArg Prod.fst v)).symm.trans (congrArg Prod.snd v))
    ((incoming s oi (congrArg Prod.snd u)).symm.trans (congrArg Prod.fst u))

theorem angle_image (g : RigidMotion) (a : X) (b : Corner s.data)
    (e : g.toEquiv '' Q (w.edges.owner a) = R (s.edges.owner b))
    (z : g.toEquiv (w.edges.p a) = s.edges.p b) :
    rawAngle D a.val = rawAngle s.data b.val := by
  have t := neighbor_image w s g a b e z
  have u := vector_ne (w.edges.edge a).1
  have v := vector_ne (previous_ne w a)
  have d : axis g ≠ 0 := norm_pos_iff.mp (by rw [axis_norm];norm_num)
  rw [turn_at,turn_at]
  by_cases h : orientation g = 1
  · rw [if_pos h,Prod.mk.injEq] at t
    rw [t.1,t.2,← z,affine,affine,if_pos h,if_pos h,DirectedAngle.turn_mul _ _ _ d u v]
  rw [if_neg h,Prod.mk.injEq] at t
  rw [t.1,t.2,← z,affine,affine,if_neg h,if_neg h,
    DirectedAngle.turn_mul _ _ _ d (by simpa using v) (by simpa using u),DirectedAngle.turn_conj]

end
end PolygonDissection.Research.RowGraph
