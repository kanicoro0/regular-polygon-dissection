import PolygonDissection.Research.RowGraph.PinBalance

/-! # The row Euler count with arbitrary prescribed outer rows -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

/-- At a link the weight is zero at a mark, two at a rim gap and
one at a fold. Every row has total two. -/
def endWeight (i : I) : ℕ := if W.gap i then 2 else if W.mark i then 0 else 1

include o

theorem two_weight (r : R) : fibre (cycle W.next) W.endWeight r = 2 := by
  obtain ⟨j,rfl⟩ := Quotient.mk_surjective r
  letI : DecidableEq (Cycles W.next) := fun _ _ => Classical.propDecidable _
  simp only [fibre,sum_filter]
  change (∑ i, if cycle W.next i = cycle W.next j then W.endWeight i else 0) = 2
  by_cases m : ∃ d, W.next.SameCycle j d ∧ W.gap d
  · obtain ⟨d,s,h⟩ := m
    rw [sum_eq_single d]
    · simp [cycle_eq,s.symm,endWeight,h]
    · intro i _ ne
      split
      · next e =>
        have z := s.symm.trans ((cycle_eq _ _ _).mp e).symm
        have no : ¬W.gap i := fun w => ne ((o.rim d h i z).2 w)
        have mark : W.mark i := ⟨(o.rim d h i z).1.trans
          (o.rim d h _ (sameCycle_apply_right.mpr z)).1.symm,no⟩
        simp [endWeight,no,mark]
      rfl
    simp
  push_neg at m
  obtain ⟨a,b,sa,sb,ne,turn,_⟩ := o.folds j m
  have t (i : I) : (if cycle W.next i = cycle W.next j then W.endWeight i else 0) =
      if i = a ∨ i = b then 1 else 0 := by
    simp only [cycle_eq]
    by_cases e : W.next.SameCycle i j
    · simp only [if_pos e,endWeight,if_neg (m _ e.symm),← turn _ e.symm]
      simp only [Track.mark,m i e.symm,not_false_eq_true,and_true]
      by_cases t : W.neg i = W.neg (W.next i) <;> simp [t]
    exact (if_neg e).trans (if_neg (by rintro (rfl|rfl); exact e sa.symm; exact e sb.symm)).symm
  simp only [t,sum_boole,Nat.cast_id]
  exact card_eq_two.mpr ⟨a,b,ne,by ext; simp⟩

variable [Fintype (Cycles W.next)]

theorem row_euler :
    W.tally WalkData.marks + 2 * Fintype.card R =
      W.sides false + W.sides true + Fintype.card I := by
  have total := sum_fibre (cycle W.next) W.endWeight
  rw [sum_congr rfl (fun i _ => W.two_weight o i),sum_const,card_univ,
    smul_eq_mul,mul_comm] at total
  rw [total,tally,W.total_marks,← W.gaps_card o,← W.gaps_card o,gaps,gaps,← card_univ,
    card_eq_sum_ones,card_eq_sum_ones,card_eq_sum_ones, sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases m : W.gap i
  · cases h : W.kind i <;> simp [endWeight,m,h,Track.mark]
  simp only [endWeight,m,false_and,if_false]
  split <;> decide

omit [Fintype (Cycles W.next)] in
/-- Choose any nonempty set U of rim gaps. In the path set B one
can use closed circuits, paths between pinned rows, and self-returns
at any other gap. Equality with coherent parities forces a balance
on both shores, with a nonpinned gap on every nonempty shore. -/
theorem pinned_bound (conn : W.Connected)
    (U : Finset I) (B : Finset F)
    (gap : ∀ i ∈ U, W.gap i) (u : U.Nonempty) (b : ∃ c, c ∉ B)
    (compat : ∀ i, W.gap i → i ∉ U →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
        W.cut.cls (i,true) = W.cut.cls (W.next i,false)) :
    2 * B.card + W.sides false + W.sides true ≤ W.tally WalkData.marks + 2 * U.card ∧
    (2 * B.card + W.sides false + W.sides true = W.tally WalkData.marks + 2 * U.card →
      (∀ c ∈ B, (W.record c).marks % 2 = if (W.record c).Closed then 0 else 1) →
      Irrational α → ∀ k, 2 ∣ W.sides k ∧ (W.Meets k → ¬ W.gaps k ⊆ U)) := by
  obtain ⟨E,fin,⟨g⟩⟩ := W.number
  letI := Fintype.ofFinite E
  letI := Fintype.ofFinite (Cycles W.next)
  let A := univ \ U.image (cycle W.next)
  have lift (i) (hi : i ∈ U) : cycle W.next i ∉ A :=
    fun m => (mem_sdiff.mp m).2 (mem_image_of_mem _ hi)
  have cnt : A.card + U.card = Fintype.card R := by
    have inj : Set.InjOn (cycle W.next) U := fun i mi j mj e =>
      ((o.rim i (gap i mi) j ((cycle_eq _ _ _).mp e)).2 (gap j mj)).symm
    exact (congrArg (A.card + ·) (card_image_of_injOn inj).symm).trans
      ((card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ)
  obtain ⟨i,m⟩ := u
  obtain ⟨le,test⟩ := g.test o conn A B ⟨_,lift i m⟩ b
    (fun j t h => compat j t (fun e => lift j e h))
  have eq := W.row_euler o
  have n := Fintype.card_congr g.pos
  rw [Fintype.card_prod,Fintype.card_bool] at n
  refine ⟨by omega,?_⟩
  intro sat good irr k
  obtain ⟨p,off,solve⟩ := test (by omega) good
  obtain ⟨even,changes⟩ := g.varied o irr p solve k
  refine ⟨even,fun meets sub => ?_⟩
  obtain ⟨j,hj,ne⟩ := changes meets
  exact ne (off _ (lift _ (sub hj)))

omit [Fintype (Cycles W.next)] in
theorem marks_mod : W.tally WalkData.marks % 2 = (W.sides false + W.sides true) % 2 := by
  letI := Fintype.ofFinite (Cycles W.next)
  have eq := W.row_euler o
  obtain ⟨E,fin,⟨g⟩⟩ := W.number
  letI := Fintype.ofFinite E
  have n := Fintype.card_congr g.pos
  rw [Fintype.card_prod,Fintype.card_bool] at n
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
