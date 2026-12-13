import PolygonDissection.Research.RowGraph.SquareBudget

/-! # A side with three changes forces a mixed vertex component under separation -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable (a : Equiangular H 4) (b : Equiangular G 6) (three : Fintype.card K = 3)

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
variable (sep : (D.wiring p).Separated)

include a b

theorem own_side {C : D.Cluster} {k : Bool} (zero : (C.val ∩ D.hostSet (!k)).card = 0) :
    ((C.val ∩ D.joints k).card : ℤ) ≤ D.allowance C := by
  let j := if k then 6 else 4
  have turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ) := by
    cases k
    · exact D.left_turn a
    exact D.right_turn b
  have h := D.joint_budget C k turn zero
  have w := D.gap46 a b C
  rw [gap,D.share_side k zero] at w
  have g : ((C.val ∩ D.joints k).card : ℝ) ≤ (D.allowance C : ℝ) := by
    cases k <;> norm_num [j,A,Nat.gcd] at w h <;> linarith
  exact_mod_cast g

include three sep

theorem overrun {C : D.Cluster} (pure : ¬D.mixed C) {k : Bool}
    (ex : D.allowance C < ((C.val ∩ D.joints k).card : ℤ)) :
    D.allowance C = 2 ∧ (C.val ∩ D.hostSet k).card = 0 ∧
      0 < (C.val ∩ D.hostSet (!k)).card ∧ C.val ∩ D.marks = C.val ∩ D.joints k := by
  have opp : 0 < (C.val ∩ D.hostSet (!k)).card :=
    Nat.pos_of_ne_zero (fun e => (not_le_of_gt ex) (D.own_side a b e))
  have nil : (C.val ∩ D.hostSet k).card = 0 := by
    unfold mixed at pure
    cases k <;> simp only [hostSet,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at opp ⊢ <;> unfold r sCount at pure <;> omega
  have low := D.allowance_nonneg a b C
  have high := D.allowance_le a b three C
  have nd : ¬D.disk C := by
    intro tree
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C.val ∩ D.joints k).card by omega)
    exact Nat.ne_of_gt (D.joint_tree p sep tree (mem_inter.mp hx).1 (mem_inter.mp hx).2) nil
  have count : 0 < D.r C + D.sCount C := by
    cases k <;> simp only [hostSet,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at opp <;> unfold r sCount <;> omega
  have e := D.units46 a b C
  have bound := D.chi_le C
  unfold disk at nd
  have sub : C.val ∩ D.joints k ⊆ C.val ∩ D.marks := by
    intro x h
    obtain ⟨m,hx⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨m,(D.joint_type hx).resolve_left
      (fun v => Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨m,v⟩⟩) nil)⟩
  have le := card_le_card sub
  unfold eCount at e
  exact ⟨by omega,nil,opp,(eq_of_subset_of_card_le sub (by omega)).symm⟩

theorem spent_no_joint {C : D.Cluster} (pure : ¬D.mixed C) (zero : D.allowance C = 0)
    (k : Bool) : (C.val ∩ D.joints k).card = 0 := by
  by_contra! n
  have g := D.overrun a b three p sep pure (k := k) (by omega)
  omega

theorem no_pure_excess (pure : D.separate) (k : Bool)
    (low : 2 ≤ (D.joints (!k)).card)
    (openOnly : (D.joints (!k)).card = 2 → D.joints (!k) ⊆ D.marks) :
    (D.joints k).card ≤ 2 := by
  by_contra! n
  obtain ⟨C,v⟩ : ∃ C : D.Cluster, D.allowance C < ((C.val ∩ D.joints k).card : ℤ) := by
    by_contra! h
    have g := sum_le_sum (s := univ) (fun C _ => h C)
    rw [← Nat.cast_sum,D.sum_card,D.allowance_total a b three] at g
    omega
  obtain ⟨spent,nil,_,exactly⟩ := D.overrun a b three p sep (pure C) v
  have all : D.joints (!k) ⊆ C.val := by
    intro x hx
    by_contra off
    have ne : D.cluster x ≠ C := mt (D.cluster_iff x C).mp off
    have z := D.spent_no_joint a b three p sep (pure _) (D.exhausted a b three spent ne) (!k)
    exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,hx⟩⟩) z
  have u := D.own_side a b (C := C) (k := !k) (by rwa [Bool.not_not])
  rw [inter_eq_right.mpr all] at u
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.joints (!k)).card by omega)
  have m := mem_inter.mpr ⟨all hx,openOnly (by omega) hx⟩
  rw [exactly] at m
  have h := ((D.mem_joints _ _).mp hx).1.symm.trans
    ((D.mem_joints _ _).mp (mem_inter.mp m).2).1
  exact Bool.not_ne_self k h

theorem mixed_spent {C : D.Cluster} (mix : D.mixed C) :
    D.allowance C = 2 ∧ D.hexTriples C = 1 ∧ D.eCount C ≤ 1 ∧
      (D.eCount C = 1 → D.squarePairs C = 1) := by
  have h := D.chi_le C
  have n := D.no_mixed_tree p sep mix
  unfold mixed at mix
  unfold disk at n
  have u := D.units46 a b C
  have t := D.allowance_le a b three C
  omega

omit three sep in
theorem unspent {C : D.Cluster} (zero : D.allowance C = 0) :
    ¬ D.mixed C ∧ (D.hit C → D.disk C) ∧
    (0 < D.sCount C → D.eCount C = 0 ∧ D.sCount C = 3) ∧ D.eCount C ≤ 1 := by
  have h := D.chi_le C
  have u := D.units46 a b C
  have g := D.disk_corners C
  unfold disk at g
  unfold hit disk mixed
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
