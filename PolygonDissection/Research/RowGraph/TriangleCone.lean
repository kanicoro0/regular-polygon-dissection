import PolygonDissection.Research.RowGraph.CircleGap

/-! # The three physical apexes and their images

The apex and the angle constraint come from the same rigid motion.
In particular a chord attaining the limiting angle yields true edges
in both placements.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

open EndpointGeometry CommonEdgeOwners

theorem at_corner {H : Set Plane} (B : Tiling H P)
    (w : LeafRawPlacement.Raw (withExterior H P)) {i : K}
    (c : trueCorner H z) (m : z ∈ P i) : trueCorner (P i) z := by
  have p := (B.mem_corners w).mpr c
  obtain ⟨d,hd⟩ := B.owner_sector w c.1 (Finset.mem_filter.mp p).1 i m
  have h := B.sharp w p d.val d.property
  rw [EndpointGeometry.IsCorner,hd,d.property] at h
  exact h

include D in
theorem image_in {i : K} (h : x ∈ P i) : (f i).toEquiv x ∈ Q i := by
  rw [← D.move]
  exact Set.mem_image_of_mem _ h

include D eq in
theorem small : BelowAltitude P a := by
  intro i x hx y hy
  have h := disk_diameter
    (D.right.piece_subset i (image_in D hx)) (D.right.piece_subset i (image_in D hy))
  rw [(f i).preserves,norm_one] at h
  linarith

include D pos eq three in
theorem assigned (i : K) : ∃ t : Fin 3, T a t ∈ P i := by
  obtain ⟨p,c,h⟩ := D.left.assigned D.t (triangle_regular pos).2.2 three (small D eq) i
  obtain ⟨t,rfl⟩ := (triangle_corners pos _).mp c
  exact ⟨t,h⟩

include D pos
variable {i : K} {t : Fin 3} (ap : T a t ∈ P i) (im : (f i).toEquiv (T a t) = z)
include ap im

omit ap in
theorem acute (hx : x ∈ Q i) (hy : y ∈ Q i) (nx : x ≠ z) (ny : y ≠ z) :
    0 < dot (diff x z) (diff y z) := by
  rw [← D.move] at hx hy
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  subst z
  rw [rigid_dot]
  exact triangle_corner_acute _ pos t p q (D.left.piece_subset i hp) (D.left.piece_subset i hq)
    (fun e => nx (congrArg _ e)) (fun e => ny (congrArg _ e))

theorem chord (hx : x ∈ Q i) (hy : y ∈ Q i)
    (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 3) :
    (∃ l, V l = z) ∧ slack z x y = 0 := by
  have mem := D.right.piece_subset i (im ▸ image_in D ap : z ∈ Q i)
  have b : 0 ≤ slack z x y := by
    rw [← D.move] at hx hy
    obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨q,hq,rfl⟩ := hy
    rw [← im,rigid_slack]
    exact contains_bound _ t (D.left.piece_subset i hp) (D.left.piece_subset i hq)
  have h : 0 ≤ dot (diff x z) (diff y z) := by
    by_cases nx : x = z
    · simp [nx,diff,dot]
    by_cases ny : y = z
    · simp [ny,diff,dot]
    exact (acute D pos im hx hy nx ny).le
  obtain ⟨e,g⟩ := long_chord u v len (disk mem) b h
  exact ⟨on_circle mem e,g⟩

theorem diameter (hx : x ∈ Q i) (hy : y ∈ Q i)
    (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 4) :
    x = z ∨ y = z := by
  by_contra! ne
  have mem := D.right.piece_subset i (im ▸ image_in D ap : z ∈ Q i)
  exact (not_lt.mpr (opposite_ends u v len (disk mem))) (acute D pos im hx hy ne.1 ne.2)

include eq three
theorem wall (hx : x ∈ Q i) (hy : y ∈ Q i)
    (c : trueCorner hexagon x) (nx : z ≠ x) (ny : y ≠ z) (e : slack z x y = 0) :
    trueEdge (Q i) z x := by
  have b := at_corner D.right D.s c hx
  rw [← D.move] at hx hy b ⊢
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  subst z
  rw [rigid_slack] at e
  obtain ⟨j,ne,m⟩ := on_wall pos t (D.left.piece_subset i hp)
    (D.left.piece_subset i hq) (fun d => ny (congrArg _ d)) e
  exact (trueEdge_image_iff _ _ _ _).mpr
    (D.left.arm_true D.t (triangle_regular pos).2.2 three (small D eq) D.count₁
      (between_corners pos ne.symm) ap m hp ((trueCorner_image_iff _ _ _).mp b)
      (fun d => nx (congrArg _ d)))

end
end PolygonDissection.Research.RowGraph.Hex
