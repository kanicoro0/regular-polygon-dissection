import PolygonDissection.Research.RowGraph.SingleGap
import PolygonDissection.Research.RowGraph.JointBudget
import PolygonDissection.Research.RowGraph.RimVisits

/-! # Equality limits the number of physical contacts

Both orientations of the proof use the same diagram. In a component
containing corners only of the opposite shore, contact is impossible
on a tree. Off a tree it has to use one of the scarce marks.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)

theorem share_side (k : Bool) {C : D.Cluster} (off : (C.val ∩ D.hostSet (!k)).card = 0) :
    D.share m n C =
      A (if k then n else m) * ((C.val ∩ D.hostSet k).card / ((if k then n else m : ℕ):ℝ)) := by
  cases k
  · change D.sCount C = 0 at off
    simp [share,off,hostSet,r]
  change D.r C = 0 at off
  simp [share,off,hostSet,sCount]

theorem other_marks (k : Bool) {C : D.Cluster} (off : (C.val ∩ D.hostSet k).card = 0) :
    (C.val ∩ D.joints k).card ≤ D.eCount C := by
  apply card_le_card
  intro x hx
  obtain ⟨mem,j⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨mem,(D.joint_type j).resolve_left ?_⟩
  intro c
  exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨mem,c⟩⟩) off

variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)

variable (pure : D.separate) (sep : (D.wiring p).Separated)
include a b win eq pure sep

theorem joint_share (k : Bool) (C : D.Cluster) :
    let j := if k then n else m
    2 * ((C.val ∩ D.joints k).card : ℝ) ≤
      (1 - (2 + (A j:ℝ)) / j) * (C.val ∩ D.hostSet k).card + D.gap m n C := by
  let j := if k then n else m
  change _ ≤ (1 - (2 + (A j:ℝ)) / j) * _ + _
  by_cases none : (C.val ∩ D.hostSet (!k)).card = 0
  · have turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ) := by
      cases k
      · exact D.left_turn a
      exact D.right_turn b
    apply le_trans (D.joint_budget C k turn none)
    rw [gap,D.share_side k none]
    unfold j
    exact le_of_eq (by ring)
  have h : D.hit C ∧ (C.val ∩ D.hostSet k).card = 0 := by
    have e := pure C
    unfold mixed at e
    unfold hit
    cases k
    · change D.sCount C ≠ 0 at none
      change _ ∧ D.r C = 0
      omega
    change D.r C ≠ 0 at none
    change _ ∧ D.sCount C = 0
    omega
  rw [h.2,Nat.cast_zero,mul_zero,zero_add]
  by_cases tree : D.disk C
  · have z : (C.val ∩ D.joints k).card = 0 := by
      by_contra ne
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      exact Nat.ne_of_gt (D.joint_tree p sep tree (mem_inter.mp hx).1 (mem_inter.mp hx).2) h.2
    rw [z,Nat.cast_zero,mul_zero]
    exact D.gap_nonneg a b (pure C)
  apply le_trans _ (D.nontree_marks a b win eq pure h.1 tree)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (D.other_marks k h.2)) (by norm_num)

theorem joint_bound (k : Bool) :
    2 * (D.joints k).card + A (if k then n else m) ≤ (if k then n else m) := by
  let j := if k then n else m
  have size : (D.hostSet k).card = j := by
    cases k
    · exact D.left_size a
    exact D.right_size b
  have hj : 0 < (j:ℝ) := by
    have lo : 3 ≤ j := by cases k; exact a.size; exact b.size
    positivity
  have s := sum_le_sum (s := univ) (fun C _ => D.joint_share p a b win eq pure sep k C)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,D.sum_card,D.sum_card,
    D.gap_two a b win eq,size] at s
  change 2 * ((D.joints k).card:ℝ) ≤ (1 - (2 + (A j:ℝ)) / j) * j + 2 at s
  rw [sub_mul,div_mul_cancel₀ _ hj.ne',one_mul] at s
  exact_mod_cast (show 2 * ((D.joints k).card:ℝ) + A j ≤ j by linarith)

end
end PolygonDissection.Research.RowGraph.Diagram
