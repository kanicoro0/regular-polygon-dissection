import PolygonDissection.Research.RowGraph.RimBlocks
import PolygonDissection.Research.RowGraph.Conditional

/-! # Discreteness of the weights on a single shore

Only the case where the sum of the two separate budgets wins
needs this accounting. We distinguish the per-component charge
from the actual count of straight marks.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section


theorem pure_share {j r t : ℕ} {z : ℤ} (hj : 3 ≤ j) (le : r ≤ j)
    (eq : 2 * ((r : ℝ) / j) = z) (par : (r - z - t : ℤ) % 2 = 0) :
    (j % 2 = 1 → 0 < r → r = j) ∧
      ∃ w : ℕ, A j * (r / (j:ℝ)) = w ∧ (w + t) % 2 = 0 := by
  have hj' : 0 < (j:ℝ) := by positivity
  have nn : 0 ≤ (r:ℝ) / j := by positivity
  have l : (r:ℝ) / j ≤ 1 := (div_le_one hj').mpr (by exact_mod_cast le)
  have h0 : (0:ℤ) ≤ z := by exact_mod_cast (show 0 ≤ (z:ℝ) by linarith)
  have h2 : z ≤ 2 := by exact_mod_cast (show (z:ℝ) ≤ 2 by linarith)
  have ac := A_cases hj
  rcases (show z = 0 ∨ z = 1 ∨ z = 2 by omega) with h|h|h
  · subst z
    have zero : (r : ℝ) / j = 0 := by push_cast at eq; linarith
    have r0 : r = 0 := by
      have := (div_eq_iff hj'.ne').mp zero
      simpa using this
    refine ⟨by omega,0,?_,by omega⟩
    rw [zero,mul_zero,Nat.cast_zero]
  · subst z
    have half : (r : ℝ) / j = 1/2 := by push_cast at eq; linarith
    have r2 : 2 * r = j := by
      rw [← mul_div_assoc,div_eq_iff hj'.ne',Int.cast_one,one_mul] at eq
      exact_mod_cast eq
    refine ⟨by omega,A j / 2,?_,by omega⟩
    have twice : (2:ℝ) * (↑(A j/2 : ℕ) : ℝ) = A j := by
      exact_mod_cast (show 2 * (A j / 2) = A j by omega)
    rw [half]
    linarith
  subst z
  have whole : (r : ℝ) / j = 1 := by push_cast at eq; linarith
  have rj : r = j := by
    rw [div_eq_iff hj'.ne',one_mul] at whole
    exact_mod_cast whole
  exact ⟨fun _ _ => rj,A j,by rw [whole,mul_one],by omega⟩

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)

def share (m n : ℕ) (C : D.Cluster) : ℝ :=
  A m * (D.r C / (m:ℝ)) + A n * (D.sCount C / (n:ℝ))

def loss (m n : ℕ) (C : D.Cluster) : ℝ :=
  D.share m n C - 2 * chi D.source C.val + D.due p C

def gap (m n : ℕ) (C : D.Cluster) : ℝ :=
  D.share m n C - 2 * chi D.source C.val + D.eCount C

theorem loss_eq (C : D.Cluster) :
    D.loss p m n C = (D.summary p C).defect m n (A m) (A n) := by
  rw [Region.defect,D.cost_eq,Int.cast_natCast]
  rfl

theorem no_cross {C : D.Cluster} (pure : ¬ D.mixed C) : D.crossing p C = 0 :=
  Nat.eq_zero_of_not_pos (fun e => pure (D.cross_corners p e))

theorem no_crossing (pure : D.separate) : (N).NoCrossing := by
  intro c
  have le : ((N).record c).crosses ≤ D.crossing p (D.tag p c) :=
    in_fibre _ (fun t => ((N).record t).crosses) rfl
  exact Nat.eq_zero_of_le_zero (le.trans_eq (D.no_cross p (pure _)))

theorem gap_loss (C) (pure : ¬ D.mixed C) :
    D.gap m n C = D.loss p m n C + ((D.eCount C : ℝ) - D.returns p C) := by
  rw [gap,loss,due,D.no_cross p pure,Nat.zero_div,zero_add]
  ring

include a b in
theorem pure_info {C : D.Cluster} (pure : ¬ D.mixed C) :
    (m % 2 = 1 → 0 < D.r C → D.r C = m) ∧
    (n % 2 = 1 → 0 < D.sCount C → D.sCount C = n) ∧
    ∃ w : ℕ, D.share m n C = w ∧ (w + D.eCount C) % 2 = 0 := by
  obtain ⟨z,e,h⟩ := D.component_angle a b C
  have lm : D.r C ≤ m := (Finset.card_le_card Finset.inter_subset_right).trans_eq (D.left_size a)
  have ln : D.sCount C ≤ n := (Finset.card_le_card Finset.inter_subset_right).trans_eq (D.right_size b)
  unfold mixed at pure
  by_cases zero : D.sCount C = 0
  · simp only [zero,Nat.cast_zero,zero_div,mul_zero,sub_zero] at e
    obtain ⟨odd,w,e',par⟩ := pure_share (t := D.eCount C) a.size lm e (by omega)
    exact ⟨odd,by omega,w,by simp [share,zero,e'],par⟩
  have nil : D.r C = 0 := by omega
  have ee : 2 * (D.sCount C / (n:ℝ)) = ((-z : ℤ) : ℝ) := by
    simp only [nil,Nat.cast_zero,zero_div,mul_zero,zero_sub] at e
    rw [Int.cast_neg,← e,neg_neg]
  obtain ⟨odd,w,e',par⟩ := pure_share (t := D.eCount C) b.size ln ee (by omega)
  exact ⟨by omega,odd,w,by simp [share,nil,e'],par⟩

theorem even_delta {w t : ℕ} {z : ℤ} (par : (w + t) % 2 = 0) :
    ∃ u : ℤ, (w:ℝ) - 2*z + t = 2*(u:ℝ) := by
  refine ⟨((w+t : ℤ)/2 - z),?_⟩
  exact_mod_cast (show (w:ℤ) - 2*z + t = 2*((w+t : ℤ)/2-z) by omega)

include a b

theorem even_gap {C} (pure : ¬ D.mixed C) : ∃ u : ℤ, D.gap m n C = 2 * (u:ℝ) := by
  obtain ⟨w,e,par⟩ := (D.pure_info a b pure).2.2
  rw [gap,e]
  exact even_delta par

theorem even_loss {C} (pure : ¬ D.mixed C) : ∃ u : ℤ, D.loss p m n C = 2 * (u:ℝ) := by
  obtain ⟨w,e,par⟩ := (D.pure_info a b pure).2.2
  have cr := D.no_cross p pure
  have h := D.marks_parity p C cr
  rw [loss,e,due,cr,Nat.zero_div,zero_add]
  exact even_delta (by omega)

variable (win : m.gcd n < W m n)
omit a b in
theorem total_share (win : m.gcd n < W m n) :
    (A m : ℝ) + A n = W m n := by
  exact_mod_cast (show A m + A n = W m n by unfold W at *; omega)

include win

theorem lower_loss (C) :
    0 ≤ D.loss p m n C ∧ (D.hit C → ¬D.disk C → 1 < D.loss p m n C) := by
  rw [loss_eq]
  obtain ⟨lo,sat⟩ := D.component_lower p a b le_rfl le_rfl (total_share win) C
  refine ⟨(D.floor_nonneg C).trans lo,fun h nd => ?_⟩
  have strict := lt_of_le_of_ne lo (fun eq => win.ne ((sat eq).1 h nd).symm)
  rwa [floor,if_pos ⟨h,nd⟩] at strict

theorem mixed_loss {C} (mix : D.mixed C) :
    (D.returns p C : ℝ) < D.loss p m n C ∧
      (¬D.disk C → 1 + (D.returns p C : ℝ) < D.loss p m n C) := by
  obtain ⟨_,e,_⟩ := D.component_angle a b C
  have heavy : 1 < D.share m n C :=
    (mixed_cost a.size b.size mix.1 mix.2 e le_rfl le_rfl (total_share win)).2 win
  rw [loss,due,Nat.cast_add]
  by_cases tree : D.disk C
  · have two := D.tree_two_crossings p tree mix.1 mix.2
    have one : 1 ≤ ((D.crossing p C / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ D.crossing p C / 2 by omega)
    rw [show chi D.source C.val = 1 from tree,Int.cast_one]
    exact ⟨by linarith,fun no => (no tree).elim⟩
  have ub := D.chi_le C
  unfold disk at tree
  have np : (chi D.source C.val : ℝ) ≤ 0 := by
    exact_mod_cast (show chi D.source C.val ≤ 0 by omega)
  have nn : 0 ≤ ((D.crossing p C / 2 : ℕ) : ℝ) := by positivity
  exact ⟨by linarith,fun _ => by linarith⟩

end
end PolygonDissection.Research.RowGraph.Diagram
