import PolygonDissection.Research.RowGraph.JointCount

/-! # Charging shared boundary points to owner-labelled vertices

The shore surplus counts all straight marks, all split host corners
and any excess over degree two elsewhere. A joint needs two owners.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafTreeSupport LeafRigidCorners LeafCornerOccurrences

abbrev surplus (k : Bool) :=
  shoreSurplus D.source D.target D.leftSet D.rightSet D.angle D.side k

/-- If only shore `k` has corners, it spends the interior angles
and the opposite shore spends the complementary reflex angles. -/
theorem pure_surplus (C : D.Cluster) (k t : Bool) {j : ℕ}
    (turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ))
    (none : (C.val ∩ D.hostSet (!k)).card = 0) :
    2 * ((∑ x ∈ C.val, D.surplus t x : ℤ) : ℝ) =
      (if k = t then 1 - 2 / (j:ℝ) else 1 + 2 / (j:ℝ)) * (C.val ∩ D.hostSet k).card -
        2 * chi D.source C.val + D.eCount C := by
  have h := D.bipartite.shore_surplus t C.val (D.cluster_closed C)
  have eq := sum_regular_turn (turn := D.turn) (m := j) (C.val ∩ D.hostSet k)
    (fun x hx => turn x (mem_inter.mp hx).2)
  rw [mul_div_right_comm] at eq
  unfold surplus eCount marks
  cases k <;> cases t <;>
    simp only [hostSet,Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false]
      at eq none h ⊢ <;>
    rw [eq,card_eq_zero.mp none,sum_empty,card_empty,Nat.cast_zero] at h <;>
    linarith only [h]

/-- The same Euler cost applies to any subset of a shore's straight
marks and split host corners. Interior marks need not be contacts. -/
theorem site_budget (C : D.Cluster) (k : Bool) (S : Finset D.V)
    (counted : ∀ y ∈ S, D.side y = k ∧ (y ∈ D.hostSet k ∨ y ∈ D.marks) ∧
      2 ≤ degree D.source D.target y) {j : ℕ}
    (turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ))
    (none : (C.val ∩ D.hostSet (!k)).card = 0) :
    2 * ((C.val ∩ S).card : ℝ) ≤
      (1 - 2 / (j:ℝ)) * (C.val ∩ D.hostSet k).card -
        2 * chi D.source C.val + D.eCount C := by
  have eq := D.pure_surplus C k k turn none
  rw [if_pos rfl] at eq
  rw [← eq]
  have bound : ((C.val ∩ S).card : ℤ) ≤ ∑ x ∈ C.val, D.surplus k x := by
    apply D.bipartite.sites_le_surplus D.genuine
    intro x hx
    obtain ⟨t,c,d⟩ := counted x hx
    exact ⟨t,c.elim (fun j => Or.imp_right Or.inl ((D.host_iff x k).mp j).1)
      (fun j => .inr (.inr j)),d⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (by norm_num)

theorem joint_budget (C : D.Cluster) (k : Bool) {j : ℕ}
    (turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ))
    (none : (C.val ∩ D.hostSet (!k)).card = 0) :
    2 * ((C.val ∩ D.joints k).card : ℝ) ≤
      (1 - 2 / (j:ℝ)) * (C.val ∩ D.hostSet k).card -
        2 * chi D.source C.val + D.eCount C :=
  D.site_budget C k (D.joints k) (fun _ h =>
    ⟨((D.mem_joints _ _).mp h).1,D.joint_type h,D.joint_degree h⟩) turn none

/-- A component with corners on just one shore may force a straight
mark on the other shore. No upper bound on vertex degrees is used. -/
theorem opposite_mark (C : D.Cluster) (k : Bool) {j : ℕ}
    (turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ))
    (none : (C.val ∩ D.hostSet (!k)).card = 0)
    (large : (1 - 2 / (j:ℝ)) * (C.val ∩ D.hostSet k).card <
      2 * chi D.source C.val + D.eCount C) :
    ∃ x ∈ C.val, x ∈ D.marks ∧ D.side x = !k := by
  by_contra! h
  have all : C.val ∩ (D.marks.filter (fun y => D.side y = k)) = C.val ∩ D.marks := by
    ext x
    simp only [mem_inter,mem_filter]
    exact ⟨fun m => ⟨m.1,m.2.1⟩,fun ⟨m,t⟩ => ⟨m,t,by
      have := h x m t
      cases k <;> simpa using this⟩⟩
  have b := D.site_budget C k (D.marks.filter (fun y => D.side y = k)) (fun y hy => by
    obtain ⟨m,e⟩ := mem_filter.mp hy
    have z := (D.mem_marks y).mp m
    exact ⟨e,.inr m,D.bipartite.ordinary_degree D.genuine y z.1 z.2.1⟩)
      turn none
  rw [all] at b
  unfold eCount at *
  linarith

end
end PolygonDissection.Research.RowGraph.Diagram
