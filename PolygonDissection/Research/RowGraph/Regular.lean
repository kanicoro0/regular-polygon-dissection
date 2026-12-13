import PolygonDissection.Research.RowGraph.Ledger

/-! # Intrinsic polygon data, without reference to the chosen subdivision

Exterior angles are measured by two *true* sides, not by a chosen
list of vertices which might have redundant collinear entries. Both
orders of the incident rays are allowed.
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

/-- The common interior angle is π(1−2/m). -/
structure Equiangular (H : Set Plane) (m : ℕ) : Prop where
  size : 3 ≤ m
  count : Nat.card {p // trueCorner H p} = m
  atCorner : ∀ p q r, trueEdge H p q → trueEdge H r p → q ≠ r →
    |DirectedAngle.turn (vector p q) (vector p r) - Real.pi| = 2 / (m : ℝ) * Real.pi

structure Equilateral (H : Set Plane) (L : ℝ) : Prop where
  pos : 0 < L
  length : ∀ p q, trueEdge H p q → Real.sqrt (sqDist p q) = L

/-- Simple polygon and convexity are the host clauses of `Tiling`. -/
structure Regular (H : Set Plane) (m : ℕ) (L : ℝ) : Prop extends
  Equiangular H m, Equilateral H L

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable {m : ℕ}
include B

theorem true_side {x : X} (hx : w.edges.owner x = none) :
    trueEdge H (w.edges.p x) (w.edges.q x) := by
  have e := w.edges.edge x
  rw [hx] at e
  unfold trueEdge at *
  simp only [B.ext_corner,Secant.outside_frontier B.host] at e
  exact e

theorem intrinsic_count :
    (corners w).card = Nat.card {p // trueCorner H p} := by
  have e : ↥(corners w) ≃ {p // trueCorner H p} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => B.mem_corners w)
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem reflex_turn (reg : Equiangular H m) (x : X) (hx : w.edges.owner x = none) :
    rawAngle D x.val = Real.pi + 2 / (m : ℝ) * Real.pi := by
  obtain ⟨i,rfl⟩ := (truePerm D).surjective x
  have hi : w.edges.owner i = none := (LeafTrueRuns.nextTrue_owner D i).symm.trans hx
  have big := B.exterior_reflex w (truePerm D i).val hx (truePerm D i).property
  have ne : w.edges.q (truePerm D i) ≠ w.edges.p i := by
    intro e
    rw [chord_angle,e,(DirectedAngle.turn_zero_iff _ _).mpr rfl] at big
    exact lt_asymm Real.pi_pos big
  have ang := reg.atCorner _ _ _ (B.true_side w hx) (B.true_side w hi) ne
  change |DirectedAngle.turn (vector (w.edges.q i) _) (vector (w.edges.q i) _) - Real.pi| = _ at ang
  rw [← chord_angle,abs_of_pos (sub_pos.mpr big)] at ang
  linarith

theorem equiangular_mass (reg : Equiangular H m) {p : Plane} (hp : p ∈ corners w) :
    1 - mass w p = 2 / (m : ℝ) := by
  obtain ⟨d,hd,ext⟩ := (B.profile w).cover _ hp
  let a : X := ⟨d,((B.profile w).stop _ ext).mpr (hd.symm ▸ hp)⟩
  have e := (B.mass_at_corner w hp ⟨_,hd⟩ ext).1
  have g : rawAngle D d = _ := B.reflex_turn w reg a ext
  exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)

end Tiling

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

variable {m n : ℕ}

theorem left_size (p : Equiangular H m) : D.leftSet.card = m :=
  D.left_count.trans ((D.left.intrinsic_count D.t).trans p.count)
theorem right_size (q : Equiangular G n) : D.rightSet.card = n :=
  D.right_count.trans ((D.right.intrinsic_count D.s).trans q.count)

theorem left_turn (p : Equiangular H m) (x : D.V) (hx : x ∈ D.leftSet) :
    D.turn x = 2 / (m : ℝ) := by
  obtain ⟨b,hc⟩ := (D.mem_left x).mp hx
  rw [turn,if_neg (by rw [b]; decide)]
  exact D.left.equiangular_mass D.t p hc

theorem right_turn (q : Equiangular G n) (x : D.V) (hx : x ∈ D.rightSet) :
    D.turn x = 2 / (n : ℝ) := by
  obtain ⟨b,hc⟩ := (D.mem_right x).mp hx
  rw [turn,if_pos b]
  exact D.right.equiangular_mass D.s q hc

/-- Derived from the measured stars and Euler, without triangulating pieces. -/
theorem loop_sum (p : Equiangular H m) (q : Equiangular G n) :
    ∑ e, D.angle e = (Fintype.card D.E : ℝ) - 2 * Fintype.card K := by
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) p.size
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) q.size
  have tp : ∑ x ∈ D.leftSet, D.turn x = 2 := by
    rw [sum_regular_turn _ (D.left_turn p),D.left_size p,
      mul_div_cancel_right₀ _ (by positivity : (m : ℝ) ≠ 0)]
  have tq : ∑ x ∈ D.rightSet, D.turn x = 2 := by
    rw [sum_regular_turn _ (D.right_turn q),D.right_size q,
      mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ≠ 0)]
  have e := D.euler_marks
  unfold CornerDeletion.euler at e
  have e' := congrArg (fun x : ℤ => (x : ℝ)) e
  push_cast at e'
  have angles := D.bipartite.total_angles
  rw [tp,tq] at angles
  linarith

theorem vertex_bound (p : Equiangular H m) (q : Equiangular G n) :
    (m : ℤ) + n + 4 - 4 * Fintype.card K + D.marks.card ≤
      2 * (max (m.gcd n) (m.gcd 2 + n.gcd 2) : ℕ) := by
  have a := p.size
  have b := q.size
  exact D.bipartite.piece_bound (D.left_turn p) (D.right_turn q) (by omega) (by omega)
    (D.left_size p) (D.right_size q) D.genuine (Fintype.card K)
    (by rw [D.loop_sum p q]; push_cast; rfl)

end Diagram

/-- A first, vertex-only, bound directly for actual tilings.
No scalar input about a graph, a choice of subdivision, or the pieces'
angle totals is present. -/
theorem equiangular_bound {K : Type*} [Fintype K] {H G : Set Plane}
    {P Q : K → Set Plane} {m n : ℕ} (B : Tiling H P) (C : Tiling G Q)
    (f : K → RigidMotion) (hf : ∀ i, (f i).toEquiv '' P i = Q i)
    (p : Equiangular H m) (q : Equiangular G n) :
    m + n + 4 ≤ 4 * Fintype.card K + 2 * max (m.gcd n) (m.gcd 2 + n.gcd 2) := by
  obtain ⟨D⟩ := Diagram.of_tilings B C hf
  have a := D.vertex_bound p q
  omega

end
end PolygonDissection.Research.RowGraph
