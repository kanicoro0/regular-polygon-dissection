import PolygonDissection.Research.RowGraph.Bands
import PolygonDissection.Research.RowGraph.RelativeCuts
import PolygonDissection.Research.RowGraph.ShoreCounts

/-! # Grounding some rows and testing the actual unoriented paths

An open path may be used in the dual graph as long as both of its
ends are on grounded rows, or they belong to the same gap. Closing
the exterior and choosing an orientation on each circuit are unnecessary. -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} (W : Wiring I)

theorem constant {Z : Sort*} (conn : W.Connected) (f : I → Z)
    (step : ∀ i, f i = f (W.next i)) (pair : ∀ i, f i = f (W.swap i)) (i j : I) :
    f i = f j := by
  induction conn i j with
  | rel i j h => rcases h with rfl|rfl; exact step _; exact pair _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

/-- Deleting one link in a cycle does not destroy connectivity. -/
theorem unbroken [Finite I] {α : ℝ} (o : W.Ordered α)
    {Z : Sort*} (f : I → Z) (step : ∀ i, ¬W.gap i → f i = f (W.next i))
    (i : I) : f i = f (W.next i) := by
  by_cases h : W.gap i
  · by_contra ne
    obtain ⟨j,m,s,t⟩ := cycle_exit (show W.next.SameCycle (W.next i) i from
      sameCycle_apply_left.mpr .rfl) (fun j => f j = f (W.next i)) rfl ne
    have g : W.gap j := Classical.byContradiction fun n => t ((step j n).symm.trans s)
    exact ne (((o.rim i h j (sameCycle_apply_left.mp m)).2 g) ▸ s)
  exact step i h

end Wiring

namespace Bands
variable {I E : Type*} {W : Wiring I} (g : Bands W E)
variable {α : ℝ} (o : W.Ordered α) (h : W.Connected)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class

/-- Either endpoint of the band as a vertex in the path graph. -/
def strand (e : E) (b : Bool) := W.cut.cls (g.pos (e,false),b)

include g h in
theorem rows_connected {Z : Sort*} (p : R → Z)
    (equal : ∀ e, p (g.row (e,false)) = p (g.row (e,true))) (i j) : p i = p j := by
  obtain ⟨i,rfl⟩ := Quotient.mk_surjective i
  obtain ⟨j,rfl⟩ := Quotient.mk_surjective j
  refine W.constant h (fun x => p (cycle W.next x))
    (fun x => congrArg p ((cycle_eq _ _ _).mpr (sameCycle_apply_right.mpr .rfl))) ?_ i j
  intro x
  obtain ⟨⟨e,b⟩,rfl⟩ := g.pos.surjective x
  rw [← g.pair]
  cases b
  · exact equal e
  exact (equal e).symm

theorem class_swap (i : I) (b : Bool) :
    W.cut.cls (W.swap i,xor b (W.flip i)) = W.cut.cls (i,b) := W.cut.cls_move (i,b)

include g o h in
theorem paths_connected [Finite I] {Z : Sort*} (q : F → Z)
    (equal : ∀ e, q (g.strand e false) = q (g.strand e true)) (i j) : q i = q j := by
  let f (x) := q (W.cut.cls (x,false))
  have atBand (e : E) (b : Bool) : f (g.pos (e,false)) = q (g.strand e b) := by
    cases b
    · rfl
    exact equal e
  have lab (x b) : q (W.cut.cls (x,b)) = f x := by
    obtain ⟨⟨e,t⟩,rfl⟩ := g.pos.surjective x
    cases t
    · exact (atBand e b).symm
    let u := g.pos (e,false)
    have k (c) : q (W.cut.cls (W.swap u,c)) = f u := by
      have r := class_swap (W := W) u (xor c (W.flip u))
      rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at r
      rw [r]
      exact (atBand e _).symm
    change q (W.cut.cls (g.pos (mate (e,false)),b)) = q (W.cut.cls (g.pos (mate (e,false)),false))
    rw [g.pair]
    exact (k b).trans (k false).symm
  obtain ⟨⟨x,b⟩,rfl⟩ := W.cut.cls_onto i
  obtain ⟨⟨y,c⟩,rfl⟩ := W.cut.cls_onto j
  rw [lab,lab]
  refine W.constant h f (W.unbroken o f ?_) ?_ x y
  · intro i n
    rw [← lab i true,← lab (W.next i) false,W.class_step n]
  intro i
  rw [← lab i false,← lab (W.swap i) (xor false (W.flip i)),class_swap]

variable [Fintype I] [Fintype E]

/-- Sum by links or by bands. Every actual reversal just interchanges
the two terms at the second occurrence. -/
theorem double_count {K : Type*} [CommSemiring K] (p : I → K) (q : F → K) :
    ∑ e, (p (g.pos (e,false)) + p (g.pos (e,true))) * (q (g.strand e false) + q (g.strand e true)) =
      ∑ i, (p i * q (W.cut.cls (i,true)) +
        p (W.next i) * q (W.cut.cls (W.next i,false))) := by
  rw [sum_add_distrib (s := (univ : Finset I)),Equiv.sum_comp W.next
    (fun i => p i * q (W.cut.cls (i,false))),← sum_add_distrib,
    ← Equiv.sum_comp g.pos,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  let x := g.pos (e,false)
  have m (b) : W.cut.cls (g.pos (e,true),b) = W.cut.cls (x,xor b (W.flip x)) := by
    change W.cut.cls (g.pos (mate (e,false)),b) = _
    rw [g.pair,← class_swap (W := W) x (xor b (W.flip x)),Bool.xor_assoc,
      Bool.xor_self,Bool.xor_false]
  rw [Fintype.sum_bool,m,m]
  unfold strand
  cases W.flip x <;> simp only [Bool.xor_true,Bool.xor_false,Bool.not_true,Bool.not_false,x] <;> ring

def twist (e : E) : Bit := 1 + W.neg (g.pos (e,false)) + W.neg (g.pos (e,true))

include h o in
/-- Row variables on A and path variables on B are complementary
at equality. A gap with a free row variable may either miss B or
belong twice to the very same path. -/
theorem relative (A : Finset R) (B : Finset F) (a : ∃ i, i ∉ A) (b : ∃ c, c ∉ B)
    (compatible : ∀ i, W.gap i → cycle W.next i ∈ A →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
        W.cut.cls (i,true) = W.cut.cls (W.next i,false)) :
    A.card + B.card ≤ Fintype.card E ∧
    (A.card + B.card = Fintype.card E →
      (∀ q : F → Bit, (∀ j ∉ B, q j = 0) →
        ∑ e, g.twist e * (q (g.strand e false) + q (g.strand e true)) = 0) →
      ∃ p : R → Bit, (∀ i ∉ A, p i = 0) ∧
        ∀ e, p (g.row (e,false)) + p (g.row (e,true)) = g.twist e) := by
  have orth (p : R → Bit) (q : F → Bit) (hp : ∀ i ∉ A, p i = 0)
      (hq : ∀ j ∉ B, q j = 0) :
      ∑ e, (p (g.row (e,false)) - p (g.row (e,true))) *
        (q (g.strand e false) - q (g.strand e true)) = 0 := by
    simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
    refine (g.double_count (p ∘ cycle W.next) q).trans ?_
    apply sum_eq_zero
    intro i _
    have s : cycle W.next (W.next i) = cycle W.next i :=
      (cycle_eq _ _ _).mpr (sameCycle_apply_left.mpr .rfl)
    rw [Function.comp_apply,Function.comp_apply,s,← mul_add]
    by_cases m : cycle W.next i ∈ A
    · have e : q (W.cut.cls (i,true)) = q (W.cut.cls (W.next i,false)) := by
        by_cases t : W.gap i
        · by_cases z : W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B
          · rw [compatible i t m z]
          exact (hq _ (not_or.mp z).1).trans (hq _ (not_or.mp z).2).symm
        rw [W.class_step t]
      rw [e,CharTwo.add_self_eq_zero,mul_zero]
    rw [hp _ m,zero_mul]
  obtain ⟨le,test⟩ := RelativeCut.duality A B _ _ _ _ a b
    (K := Bit) (fun _ => g.rows_connected h _) (fun _ => g.paths_connected o h _) orth
  refine ⟨le,fun eq hz => ?_⟩
  specialize test eq g.twist
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two] at test
  exact test hz

end Bands

end
end PolygonDissection.Research.RowGraph
