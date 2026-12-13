import PolygonDissection.Research.RowGraph.TwoContacts
import PolygonDissection.Research.RowGraph.ContactBudget
import PolygonDissection.Research.RowGraph.SideSites

/-! # The unmarked hexagon tree if the two rims do not communicate -/
namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (square a) hexagon P Q f) (pos : 0 < a) (eq : 2*a^2 = 3*Real.sqrt 3)
    (three : Fintype.card K = 3)
variable {k : K} {i j : Fin 6}

open Tiling EndpointGeometry Finset

open CornerDeletion LeafComponentBalance LeafPairTransport
local notation "N" => D.wiring pos
variable (sep : (D.wiring pos).Separated)

include D pos eq three

omit three in
theorem open_only (k : Bool) (two : (D.joints k).card = 2) : D.joints k ⊆ D.marks := by
  intro x hx
  obtain ⟨b,m⟩ := (D.mem_joints x k).mp hx
  cases k
  · obtain ⟨E⟩ := square_index D pos
    apply (D.mark₁ x b).mpr
    change Joint (square a) P (D.point x) at m
    exact D.left.exterior_mark _ m.1 (D.active₁ x b) (D.left.no_corner_joint _ E
      (two_square D eq E two).2 _ m)
  obtain ⟨E⟩ := hexagon_index D
  apply (D.mark₂ x b).mpr
  change Joint hexagon Q (D.point x) at m
  exact D.right.exterior_mark _ m.1 (D.active₂ x b) (D.right.no_corner_joint _ E
    (two_hex D eq E two).2 _ m)

include sep
theorem must_mix : ∃ C, D.mixed C := by
  by_contra! pure
  have e := joint_gap D pos eq three
  have l := D.no_pure_excess (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep pure false
    ((D.right.joint_lower (by omega)).trans_eq (D.contact_count true)) (open_only D pos eq true)
  have r := D.no_pure_excess (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep pure true
    ((D.left.joint_lower (by omega)).trans_eq (D.contact_count false)) (open_only D pos eq false)
  omega

variable {C : D.Cluster} (mix : D.mixed C)
include mix
omit eq in
theorem elsewhere {B : D.Cluster} (n : B ≠ C) : D.allowance B = 0 :=
  D.exhausted (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three (D.mixed_spent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep mix).1 n

omit eq in
theorem only_joint {x k} (m : x ∈ D.joints k) : D.cluster x = C := by
  by_contra n
  have z := elsewhere D pos three sep mix n
  have h := D.spent_no_joint (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep (D.unspent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular z).1 z k
  exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,m⟩⟩) h

theorem one_seam {x} (m : x ∈ D.marks) (e : D.cluster x = C) : x ∈ D.joints false := by
  have h := (D.mixed_spent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep mix).2.2.1
  obtain ⟨s,t⟩ := card_pos.mp (square_mark D pos eq three)
  have j := D.mid₁_mem t
  have u := only_joint D pos three sep mix j.2
  have same := card_le_one.mp (show (C.val ∩ D.marks).card ≤ 1 from h)
    x (mem_inter.mpr ⟨(D.cluster_iff _ _).mp e,m⟩) _
    (mem_inter.mpr ⟨(D.cluster_iff _ _).mp u,j.1⟩)
  exact same.symm ▸ j.2

omit eq in
theorem unmarked_tree : ∃ B, D.disk B ∧ D.r B = 0 ∧ D.sCount B = 3 ∧ D.eCount B = 0 := by
  have u := (D.mixed_spent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep mix).2.1
  have total := D.triple_count (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular
  have sq := sum_erase_add _ D.hexTriples (mem_univ C)
  rw [total,u] at sq
  obtain ⟨B,hb,e⟩ : ∃ B ∈ univ.erase C, D.hexTriples B ≠ 0 := by
    by_contra! no
    have t := sum_eq_zero no
    omega
  have z := elsewhere D pos three sep mix (mem_erase.mp hb).1
  obtain ⟨p,t,g,_⟩ := D.unspent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular z
  have h : 0 < D.sCount B := by have := D.units46 (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular B; omega
  unfold Diagram.mixed at p
  exact ⟨B,t (show 0 < D.r B + D.sCount B by omega),by omega,(g h).2,(g h).1⟩

theorem marks_reach_square {i} (m : (N).mark i) :
    ((N).part ((N).block i)).Meets false := by
  let c := (N).cut.cls (i,true)
  let B := D.tag pos c
  have mem : D.site (i,true) ∈ B.val := (D.tag_eq pos _ B).mp rfl
  have mark := D.actual_mark pos i m
  by_cases n : B = C
  · obtain ⟨d,v,k,w⟩ := D.joint_block pos m (one_seam D pos eq three sep mix mark
      (((D.cluster_iff _ _).mpr mem).trans n))
    exact ((N).meets_iff _ _).mpr ⟨d,k,v,w⟩
  have z := elsewhere D pos three sep mix n
  obtain ⟨_,tree,u,_⟩ := D.unspent (square_regular pos).2.2.toEquiangular
    hexagon_regular.2.2.toEquiangular z
  have h : 0 < D.eCount B := card_pos.mpr ⟨_,mem_inter.mpr ⟨mem,mark⟩⟩
  have zero := D.units46 (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular B
  have l := D.chi_le B
  have s : D.sCount B = 0 := Nat.eq_zero_of_not_pos (fun e => (Nat.ne_of_gt h) (u e).1)
  have r : 0 < D.r B := by
    have a : D.allowance B = 0 := z
    have q := D.disk_corners B
    unfold Diagram.disk at q
    omega
  exact (D.tree_shore pos sep (tree (show 0 < D.r B + D.sCount B by omega)) (c := c)
    rfl false).mpr r

end
end PolygonDissection.Research.RowGraph.SquareHex
