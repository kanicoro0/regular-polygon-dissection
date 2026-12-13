import PolygonDissection.Research.RowGraph.IntegralShare

/-! # A mixed vertex component at equality would consume all row slack

The argument keeps components disjoint. A vertex component with a
corner and with positive cycle rank costs strictly more than one.
A mixed component costs strictly more than its odd returns. These
two charges can occur in the same component.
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

theorem two_le_total {X A : Type*} [Fintype X] [AddCommMonoid A]
    [PartialOrder A] [IsOrderedAddMonoid A] (f : X → A) (zero : ∀ x, 0 ≤ f x)
    {u v : X} (ne : u ≠ v) : f u + f v ≤ ∑ x, f x := by
  rw [← sum_pair ne]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => zero x)

theorem small_odd {k : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (win : m.gcd n < W m n)
    (eq : m+n+6 = 4*k + W m n) : m % 2 = 1 ∨ n % 2 = 1 := by
  rw [W,max_eq_left (by unfold W at win; omega : m.gcd n ≤ A m + A n)] at eq
  have := A_cases hm
  have := A_cases hn
  omega

theorem returning (c : F) : ((N).record c).odd ≤ D.returns p (D.tag p c) :=
  in_fibre (D.tag p) (fun t => ((N).record t).odd) (x := c) rfl

include a b

theorem odd_side_mixed {T : D.Cluster} (mix : D.mixed T) {k : Bool}
    (odd : (D.hostSet k).card % 2 = 1) {c : F} (v : 0 < ((N).record c).visits k) :
    D.mixed (D.tag p c) := by
  by_contra pure
  have ne : D.tag p c ≠ T := fun e => pure (e.symm ▸ mix)
  have t : 0 < (T.val ∩ D.hostSet k).card := by
    cases k
    · exact mix.1
    exact mix.2
  have l := two_le_total (fun C : D.Cluster => (C.val ∩ D.hostSet k).card)
    (fun _ => Nat.zero_le _) ne
  rw [D.sum_card] at l
  have small : ((D.tag p c).val ∩ D.hostSet k).card < (D.hostSet k).card :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right t) l
  have own := D.pure_info a b pure
  cases k
  · change (D.leftSet.card % 2) = 1 at odd
    change D.r (D.tag p c) < D.leftSet.card at small
    rw [D.left_size a] at odd small
    exact small.ne (own.1 odd ((D.visits_left p _).mp ⟨c,rfl,v⟩))
  change (D.rightSet.card % 2) = 1 at odd
  change D.sCount (D.tag p c) < D.rightSet.card at small
  rw [D.right_size b] at odd small
  exact small.ne (own.2.1 odd ((D.visits_right p _).mp ⟨c,rfl,v⟩))

variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)

include win eq

theorem balance :
    ∑ C, D.loss p m n C + D.residue p = 2 := by
  have e : 4*(Fintype.card K:ℤ) - m - n - 4 + W m n = 2 := by omega
  simp only [D.loss_eq,D.decomposition p a b (total_share win),e]
  norm_num

variable (pay : Wiring.Pays (D.wiring p))
include pay

theorem pure_disk {C : D.Cluster} (pure : ¬D.mixed C) (hit : D.hit C)
    {T} (mix : D.mixed T) : D.disk C := by
  by_contra nd
  obtain ⟨u,e⟩ := D.even_loss p a b pure
  have pos := (D.lower_loss p a b win C).2 hit nd
  have lo : (1:ℤ) ≤ u := by
    have f : (0:ℤ) < u := by exact_mod_cast (show 0 < (u:ℝ) by linarith)
    omega
  have low : (1:ℝ) ≤ u := by exact_mod_cast lo
  have nn := (D.mixed_loss p a b win mix).1
  have ne : C ≠ T := by rintro rfl; exact pure mix
  have l := two_le_total (D.loss p m n) (fun t => (D.lower_loss p a b win t).1) ne
  have r : (0:ℝ) ≤ D.residue p := by exact_mod_cast D.residue_nonneg p pay
  have t : 0 ≤ (D.returns p T : ℝ) := by positivity
  linarith [D.balance p a b win eq]

theorem no_slack {C : D.Cluster} (hit : D.hit C) (nd : ¬ D.disk C) :
    D.residue p = 0 ∧ ∑ T, D.loss p m n T = 2 := by
  have l := single_le_sum (f := D.loss p m n)
    (fun t _ => (D.lower_loss p a b win t).1) (mem_univ C)
  have h := (D.lower_loss p a b win C).2 hit nd
  have e := D.balance p a b win eq
  have small : D.residue p < 1 := by exact_mod_cast (show (D.residue p:ℝ) < 1 by linarith)
  have nonneg := D.residue_nonneg p pay
  have z : D.residue p = 0 := by omega
  exact ⟨z,by simpa [z] using e⟩

theorem no_odd {C : D.Cluster} (hit : D.hit C) (nd : ¬D.disk C)
    (T : D.Cluster) (type : ¬ D.hit T ∨ D.mixed T) : D.returns p T = 0 := by
  have total := (D.no_slack p a b win eq pay hit nd).2
  by_cases same : C = T
  · subst T
    have l := single_le_sum (f := D.loss p m n)
      (fun t _ => (D.lower_loss p a b win t).1) (mem_univ C)
    have h := (D.mixed_loss p a b win (type.resolve_left (not_not.mpr hit))).2 nd
    exact Nat.eq_zero_of_not_pos (fun pos => by
      have : (1:ℝ) ≤ D.returns p C := by exact_mod_cast pos
      linarith)
  have l := two_le_total (D.loss p m n) (fun t => (D.lower_loss p a b win t).1) same
  have h := (D.lower_loss p a b win C).2 hit nd
  have lo : (D.returns p T : ℝ) ≤ D.loss p m n T := by
    rcases type with miss|mix
    · rw [loss_eq]
      exact D.missed_bound p miss
    exact (D.mixed_loss p a b win mix).1.le
  have f : D.returns p T < 1 := by
    exact_mod_cast (show (D.returns p T : ℝ) < 1 by linarith)
  omega

theorem mixed_forces_cycle (vis : D.Visible) {T} (mix : D.mixed T) :
    ∃ C, D.hit C ∧ ¬ D.disk C := by
  by_contra! trees
  have strict : 0 < D.loss p m n T :=
    lt_of_le_of_lt (by positivity) (D.mixed_loss p a b win mix).1
  have nn (c) := (D.lower_loss p a b win c).1
  have eq' := D.balance p a b win eq
  rcases D.all_on_trees p pay vis trees with two|⟨C,miss,two⟩
  · have lo : (2:ℝ) ≤ D.residue p := by exact_mod_cast two
    linarith [single_le_sum (f := D.loss p m n) (fun t _ => nn t) (mem_univ T)]
  have ne : C ≠ T := fun e => miss (e.symm ▸ Nat.add_pos_left mix.1 _)
  have two' : (2:ℝ) ≤ D.returns p C := by exact_mod_cast two
  have lo : (D.returns p C:ℝ) ≤ D.loss p m n C := by
    rw [loss_eq]
    exact D.missed_bound p miss
  have r : (0:ℝ) ≤ D.residue p := by exact_mod_cast D.residue_nonneg p pay
  linarith [two_le_total _ nn ne]

end
end PolygonDissection.Research.RowGraph.Diagram
