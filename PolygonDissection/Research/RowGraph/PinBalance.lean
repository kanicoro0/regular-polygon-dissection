import PolygonDissection.Research.RowGraph.PathTest

/-! # The actual row lengths and the cost of pinning a shore -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

def gaps (k : Bool) := univ.filter fun i => W.gap i ∧ W.kind i = k

theorem gaps_mem (k i) : i ∈ W.gaps k ↔ W.gap i ∧ W.kind i = k :=
  mem_filter.trans (and_iff_right (mem_univ i))

include o

theorem gap_visits (k) : W.tally (fun d => d.visits k) = 2 * (W.gaps k).card := by
  have sum : W.tally (fun d => d.visits k) =
      ∑ d, if W.join d = d ∧ W.kind d.1 = k then 1 else 0 := sum_fibre _ _
  rw [sum,W.port_sum,gaps,card_eq_sum_ones,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [W.join_eq,Track.node,if_true,Bool.false_eq_true,if_false,
    Equiv.symm_apply_apply,o.shore]
  split <;> decide

theorem gaps_card (k) : (W.gaps k).card = W.sides k := by
  rw [sides,W.gap_visits o]
  omega

theorem sees (k) : W.Meets k ↔ 0 < W.sides k := by
  rw [← W.gaps_card o,card_pos]
  constructor
  · intro h
    obtain ⟨⟨i,b⟩,fix,s⟩ := (W.meets_port k).mp h
    refine ⟨W.node (i,b),(W.gaps_mem _ _).mpr ⟨(W.join_eq _).mp fix,?_⟩⟩
    cases b
    · exact (o.shore _).symm.trans ((congrArg W.kind (W.next.apply_symm_apply i)).trans s)
    exact s
  rintro ⟨i,m⟩
  obtain ⟨a,b⟩ := (W.gaps_mem k i).mp m
  exact (W.meets_port _).mpr ⟨(i,true),(W.join_eq _).mpr a,b⟩

end Wiring

namespace Bands
variable {I E : Type*} [Fintype I] [Fintype E] {W : Wiring I} (g : Bands W E)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

include o in
/-- Cancellation of whole bands and telescoping along each row
recover the signed lengths at the gaps. -/
theorem signed_gap (p : R → Bit)
    (hp : ∀ e, p (g.row (e,false)) + p (g.row (e,true)) = g.twist e) :
    ((∑ i ∈ W.gaps false, sign (p (cycle W.next i)) : ℤ) : ℝ) +
      ((∑ i ∈ W.gaps true, sign (p (cycle W.next i)) : ℤ) : ℝ) * α = 0 := by
  let u (i : I) : ℝ := sign (p (cycle W.next i))
  have t : ∑ i, u i * (W.r i - W.l i) = 0 := by
    have len (i) : W.r (g.pos i) - W.l (g.pos i) = (sign (W.neg (g.pos i)) : ℝ) * g.length i.1 := by
      rw [← g.length_eq]
      simp only [Track.len,Track.neg]
      split
      · rename_i h
        simp [sign,abs_of_neg (sub_neg.mpr h)]
      rename_i h
      simp [sign,abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]
    rw [← Equiv.sum_comp g.pos,Fintype.sum_prod_type]
    apply sum_eq_zero
    intro e _
    have cancel := cancel_sign _ _ _ _ (hp e).symm
    have z := congrArg (fun i : ℤ => (i : ℝ)) cancel
    dsimp only at z
    push_cast at z
    rw [Fintype.sum_bool,len,len,← mul_assoc,← mul_assoc,← add_mul,add_comm]
    exact (congrArg (· * g.length e) z).trans (zero_mul _)
  have telesc : ∑ i, u i * W.l (W.next i) = ∑ i, u i * W.l i := by
    refine Eq.trans ?_ (Equiv.sum_comp W.next (fun i => u i * W.l i))
    apply sum_congr rfl
    intro i _
    simp only [u,(cycle_eq W.next (W.next i) i).mpr (sameCycle_apply_left.mpr .rfl)]
  simp only [mul_sub,sum_sub_distrib] at t
  rw [← telesc,← sum_sub_distrib] at t
  refine Eq.trans ?_ t
  push_cast
  rw [Wiring.gaps,Wiring.gaps,sum_filter,sum_filter,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub]
  by_cases m : W.gap i
  · rw [o.reset i m]
    cases h : W.kind i <;> simp [h,m,u]
  rw [not_ne_iff.mp m]
  simp [m]

include o in
/-- No set of fixed rows can contain a whole nonempty shore, and
each shore must have even size. This is where the length ratio matters. -/
theorem varied (irr : Irrational α) (p : R → Bit)
    (hp : ∀ e, p (g.row (e,false)) + p (g.row (e,true)) = g.twist e) (k : Bool) :
    2 ∣ W.sides k ∧ (W.Meets k → ∃ i ∈ W.gaps k, p (cycle W.next i) ≠ 0) := by
  have z := separate irr (g.signed_gap o p hp)
  have b : ∑ i ∈ W.gaps k, sign (p (cycle W.next i)) = 0 := by
    cases k; exact z.1; exact z.2
  rw [← W.gaps_card o]
  constructor
  · rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
    have r := congrArg (fun n : ℤ => (n : Bit)) b
    have one (x : Bit) : (sign x : Bit) = 1 := by
      unfold sign
      split <;> simp [ZMod.neg_eq_self_mod_two]
    simpa only [Int.cast_sum,Int.cast_zero,one,sum_const,nsmul_eq_mul,mul_one] using r
  intro t
  by_contra! no
  rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun i m => by rw [no i m];rfl),
    sum_const,nsmul_eq_mul,mul_one] at b
  exact (Nat.ne_of_gt ((W.sees o k).mp t)) ((W.gaps_card o k).symm.trans (by exact_mod_cast b))

end Bands

end
end PolygonDissection.Research.RowGraph
