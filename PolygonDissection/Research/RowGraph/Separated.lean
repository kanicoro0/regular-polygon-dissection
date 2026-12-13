import PolygonDissection.Research.RowGraph.MixedBudget

/-! # Equality separates both vertex components and row components

The Euler count uses the full set of vertex components. Visibility
is needed only when every corner lies on a tree.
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

variable {α : ℝ} (o : (D.wiring p).Ordered α) (irr : Irrational α)
variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)
variable (vis : D.Visible)
include a b win eq o irr vis

theorem separate_vertices : D.separate := by
  intro T mix
  have pay := (N).pays o irr
  obtain ⟨C,hit,nd⟩ := D.mixed_forces_cycle p a b win eq pay vis mix
  have no := D.no_odd p a b win eq pay hit nd
  have closed : (N).EvenCycles := by
    intro c hc
    apply Nat.eq_zero_of_le_zero
    apply (D.returning p c).trans
    rw [no _ (by
      by_cases h : D.hit (D.tag p c)
      · exact .inr (by
          by_contra pure
          exact D.tree_open p c (D.pure_disk p a b win eq pay pure h mix) hc)
      exact .inl h)]
  obtain ⟨k,odd⟩ : ∃ k, (D.hostSet k).card % 2 = 1 := by
    rcases small_odd a.size b.size win eq with l|r
    · exact ⟨false,by change D.leftSet.card % 2 = 1; rw [D.left_size a,l]⟩
    exact ⟨true,by change D.rightSet.card % 2 = 1; rw [D.right_size b,r]⟩
  have clean : (N).Clean k := by
    intro c hc
    exact Nat.eq_zero_of_le_zero ((D.returning p c).trans_eq (no _
      (.inr (D.odd_side_mixed p a b mix odd hc))))
  have zero := (D.no_slack p a b win eq pay hit nd).1
  have tight : (N).tally WalkData.charge = 2 * (N).tally WalkData.marks := by
    rw [← D.sum_due,D.tally_marks]
    rw [residue,← Nat.cast_sum] at zero
    omega
  have even := (N).tight_shore o irr clean closed tight
  rw [D.tally_visits] at even
  omega

theorem separate_rows : (N).Separated := by
  have pure := D.separate_vertices p a b o irr win eq vis
  by_contra mix
  have extra := (N).simultaneous o irr (D.no_crossing p pure) mix
  rw [← D.sum_due,D.tally_marks] at extra
  have two : 2 ≤ D.residue p := by
    rw [residue,← Nat.cast_sum]
    omega
  have pay := (N).pays o irr
  have e := D.balance p a b win eq
  have nn (c) (_ : c ∈ (univ : Finset D.Cluster)) := (D.lower_loss p a b win c).1
  have lo : (2:ℝ) ≤ D.residue p := by exact_mod_cast two
  have total := sum_nonneg nn
  have each (c) : D.loss p m n c = 0 :=
    le_antisymm (by linarith [single_le_sum nn (mem_univ c)]) (nn c (mem_univ _))
  have tree (c) (h : D.hit c) : D.disk c := by
    by_contra nd
    linarith [(D.lower_loss p a b win c).2 h nd,each c]
  have cycles : (N).EvenCycles := by
    intro c hc
    have miss : ¬ D.hit (D.tag p c) := fun h => D.tree_open p c (tree _ h) hc
    have le : (D.returns p (D.tag p c) : ℝ) ≤ D.loss p m n (D.tag p c) := by
      rw [loss_eq]
      exact D.missed_bound p miss
    rw [each] at le
    exact Nat.eq_zero_of_le_zero ((D.returning p c).trans (by exact_mod_cast le))
  have loops : (N).Loop := by
    obtain ⟨c,nd⟩ := D.visible_class p vis
    have miss : ¬0 < D.r (D.tag p c) + D.sCount (D.tag p c) := fun h => nd (tree _ h)
    exact ⟨c,D.no_corners_closed p _ (by omega) (by omega)⟩
  have four : 4 ≤ D.residue p := by
    rw [if_pos ⟨cycles,loops⟩] at extra
    rw [residue,← Nat.cast_sum]
    omega
  have : (4:ℝ) ≤ D.residue p := by exact_mod_cast four
  linarith

end
end PolygonDissection.Research.RowGraph.Diagram
