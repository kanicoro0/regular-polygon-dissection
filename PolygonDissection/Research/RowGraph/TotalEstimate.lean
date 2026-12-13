import PolygonDissection.Research.RowGraph.RimBlocks

/-! # Additivity and equality for the two shore estimates -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

def taxes := ∑ b, (W.part b).toll
def reserve := ∑ b, (W.part b).circuits
def total := W.crossings + W.oddEnds false + W.oddEnds true + W.reserve + 2*W.taxes

theorem sum_odd_ends (k) : ∑ b, (W.part b).oddEnds k = W.oddEnds k :=
  (W.tally_parts _).symm

theorem sum_odd_cycles : ∑ b, (W.part b).oddCycles = W.oddCycles :=
  (W.tally_parts _).symm

theorem cycle_reserve : W.oddCycles ≤ W.reserve := by
  rw [← W.sum_odd_cycles]
  exact sum_le_sum fun b _ => Nat.le_add_right _ _

theorem even_reserve (none : W.EvenCycles) (loop : W.Loop) : 2 ≤ W.reserve := by
  obtain ⟨c,hc⟩ := loop
  obtain ⟨⟨b,y⟩,rfl⟩ := W.partition.surjective c
  change (W.record (W.pieceClass b y)).Closed at hc
  rw [W.record_piece] at hc
  have two : 2 ≤ (W.part b).circuits := by
    rw [circuits,if_pos ⟨W.even_part none b,y,hc⟩]
    omega
  exact two.trans (single_le_sum (f := fun j => (W.part j).circuits)
    (fun _ _ => Nat.zero_le _) (mem_univ _))

variable (h : ∀ b, (W.part b).Bounds)
include h

theorem sum_sides (k) : ∑ b, (W.part b).sides k = W.sides k := by
  rw [sides,W.tally_parts]
  have g := sum_congr (s₁ := univ) rfl (fun b _ => (h b).ends k)
  rw [g,← mul_sum];omega

theorem sum_crossings : ∑ b, (W.part b).crossings = W.crossings := by
  rw [crossings,W.tally_parts]
  have g := sum_congr (s₁ := univ) rfl (fun b _ => (h b).cross)
  rw [g,← mul_sum];omega

theorem total_eq : W.total = ∑ b, (W.part b).bill := by
  simp only [total,bill,sum_add_distrib,← mul_sum,W.sum_crossings h,W.sum_odd_ends,taxes,reserve]

theorem total_le : W.total ≤ W.tally WalkData.marks := by
  rw [W.total_eq h,W.tally_parts]
  exact sum_le_sum fun b _ => (h b).bound

theorem paid (eq : W.total = W.tally WalkData.marks) (b) :
    (W.part b).bill = (W.part b).tally WalkData.marks := by
  rw [W.total_eq h,W.tally_parts] at eq
  exact (sum_eq_sum_iff_of_le (fun j _ => (h j).bound)).mp eq _ (mem_univ b)

theorem sum_mix : ∑ b, ((W.part b).crossings + (W.part b).toll) = W.crossings + W.taxes :=
  by rw [sum_add_distrib,W.sum_crossings h];rfl

theorem total_mix (m : ¬W.Separated) : 1 ≤ W.crossings + W.taxes := by
  obtain ⟨b,hb⟩ := not_forall.mp m
  rw [← W.sum_mix h]
  exact ((W.part b).toll_pos (not_not.mp hb)).trans
    (single_le_sum (f := fun j => (W.part j).crossings + (W.part j).toll)
      (fun _ _ => Nat.zero_le _) (mem_univ _))

theorem twice_cross : W.tally WalkData.crosses = 2 * W.crossings := by
  rw [W.tally_parts,← W.sum_crossings h,mul_sum]
  exact sum_congr rfl fun b _ => (h b).cross

/-- If the two even rims communicate using at most two marks,
all the marks are in one block and there is no odd return or
closed circuit. -/
theorem small_total (m : ¬W.Separated) (ev : ∀ k, 2 ∣ W.sides k)
    (small : W.tally WalkData.marks ≤ 2) :
    W.tally WalkData.marks = 2 ∧ 0 < W.crossings ∧
    W.tally WalkData.odd = 0 ∧ W.reserve = 0 := by
  obtain ⟨b,hb⟩ := not_forall.mp m
  have mix := not_not.mp hb
  let q (j) := (W.part j).tally WalkData.marks
  have lower : 2 ≤ q b := (h b).mixing mix
  have total : ∑ j, q j = W.tally WalkData.marks := (W.tally_parts _).symm
  have rem := sum_erase_add _ q (mem_univ b)
  rw [total] at rem
  have zero (j) (ne : j ≠ b) : q j = 0 := (sum_eq_zero_iff.mp
    (show ∑ t ∈ univ.erase b, q t = 0 by omega) j (mem_erase.mpr ⟨ne,mem_univ _⟩))
  have even (k) : 2 ∣ (W.part b).sides k := by
    have l := sum_erase_add _ (fun j => (W.part j).sides k) (mem_univ b)
    rw [W.sum_sides h] at l
    dsimp only at l
    have e : 2 ∣ ∑ j ∈ univ.erase b, (W.part j).sides k := by
      apply dvd_sum
      intro j hj
      have z : (W.part j).tally WalkData.marks = 0 := zero _ (mem_erase.mp hj).1
      have parity := (h j).parity
      have no : ¬(W.part j).Both := by
        intro a
        have := (h j).mixing a
        omega
      rw [Both,(h j).rim,(h j).rim] at no
      cases k <;> omega
    have := ev k
    omega
  obtain ⟨x,u,v,c⟩ := (h b).small mix (even false) (even true)
    (show q b ≤ 2 by omega)
  have odd : W.tally WalkData.odd = 0 := by
    rw [W.tally_parts]
    apply sum_eq_zero
    intro j _
    by_cases e : j = b
    · subst j
      rw [Wiring.odd_split,u,v]
      unfold circuits at c
      omega
    exact Nat.eq_zero_of_le_zero ((W.part j).odd_le.trans_eq (zero j e))
  refine ⟨by omega,?_,odd,?_⟩
  · rw [← W.sum_crossings h]
    exact x.trans_le (single_le_sum (f := fun j => (W.part j).crossings)
      (fun _ _ => Nat.zero_le _) (mem_univ b))
  apply sum_eq_zero
  intro j _
  by_cases e : j = b
  · rwa [e]
  have z : (W.part j).bill ≤ 0 := (h j).bound.trans_eq (zero _ e)
  unfold bill at z
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
