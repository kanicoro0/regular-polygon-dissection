import PolygonDissection.Research.RowGraph.PathCosts

/-! # A first mark on every row of one rim -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- Count the gaps directly, without orienting the outer circuits. -/
theorem gap_count {α : ℝ} (o : W.Ordered α) (k : Bool) :
    W.sides k = (univ.filter fun i => W.gap i ∧ W.kind i = k).card := (W.gaps_card o k).symm

def AllSplit (k : Bool) := ∀ i, W.gap i → W.kind i = k → W.mark (W.next i)

omit [Fintype I] in
theorem AllSplit.restrict {W : Wiring I} {k} (h : W.AllSplit k) (B : W.Block) :
    (W.part B).AllSplit k := fun i g t =>
  ((W.embedding B).mark _).mp (h i.val (((W.embedding B).gap i).mpr g) t)

variable {α : ℝ} (o : W.Ordered α) {k : Bool} (sp : W.AllSplit k)
include o sp

theorem split_cost :
    W.sides k ≤ W.tally WalkData.marks ∧
    (W.sides k = W.tally WalkData.marks →
      ∀ j, W.mark j → W.gap (W.next.symm j) ∧ W.kind j = k) := by
  let S := univ.filter (fun i => W.gap i ∧ W.kind i = k)
  let T := univ.filter W.mark
  have sub : S.image W.next ⊆ T := by
    intro i m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_univ _,sp j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2⟩
  have n : (S.image W.next).card = W.sides k :=
    (card_image_of_injective S W.next.injective).trans (W.gap_count o k).symm
  have q : W.tally WalkData.marks = T.card := by
    rw [tally,W.total_marks,sum_boole,Nat.cast_id]
  refine ⟨by rw [← n,q]; exact card_le_card sub,?_⟩
  intro eq j hj
  have same := eq_of_subset_of_card_le sub (by rw [n,eq,q])
  have h : j ∈ S.image W.next := same.symm ▸ (show j ∈ T from mem_filter.mpr ⟨mem_univ _,hj⟩)
  obtain ⟨i,m,rfl⟩ := mem_image.mp h
  rw [Equiv.symm_apply_apply,o.shore]
  exact (mem_filter.mp m).2

theorem split_rows (off : ¬W.Meets (!k)) (eq : W.sides k = W.tally WalkData.marks) (i : I) :
    W.kind i = k ∧ (W.gap i ∨ W.mark i) ∧ W.next (W.next i) = i := by
  have first := (W.split_cost o sp).2 eq
  have g : ∃ j, W.next.SameCycle i j ∧ W.gap j := by
    by_contra! no
    obtain ⟨_,_,_,_,_,_,j,hj,m⟩ := o.folds i no
    exact no _ (sameCycle_inv_apply_right.mpr hj) (first _ m).1
  obtain ⟨j,s,t⟩ := g
  have all (z : I) (h : W.next.SameCycle j z) : W.gap z ∨ W.mark z := by
    by_cases v : W.gap z
    · exact .inl v
    exact .inr ⟨(o.rim j t z h).1.trans (o.rim j t _ h.apply_right).1.symm,v⟩
  have side (l) (h : W.gap l) : W.kind l = k := by
    by_contra ne
    exact off ((W.meets_port _).mpr ⟨(l,true),(W.join_eq _).mpr h,Bool.eq_not_of_ne ne⟩)
  have cycle (l : I) (h : W.next.SameCycle j l) (a : W.gap l) :
      W.next (W.next l) = l := by
    have m := sp l a (side _ a)
    apply (o.rim l a _ (.apply_right (.apply_right .rfl))).2
    apply (all _ h.apply_right.apply_right).resolve_right
    intro bad
    have e := (first _ bad).1
    rw [Equiv.symm_apply_apply] at e
    exact m.2 e
  have u := all i s.symm
  refine ⟨u.elim (side _) (fun m => (first _ m).2),u,?_⟩
  rcases u with h|m
  · exact cycle _ s.symm h
  have e := cycle _ (sameCycle_inv_apply_right.mpr s.symm) (first _ m).1
  simpa using congrArg W.next e

/-- At equality the rows have exactly two intervals. Each interval
has one exposed end. Every non-exposed link is a straight mark. -/
theorem split_ends (off : ¬W.Meets (!k)) (eq : W.sides k = W.tally WalkData.marks)
    (i : I) :
    W.kind i = k ∧ (W.join (i,true) = (i,true) ↔ ¬W.join (i,false) = (i,false)) ∧
    (∀ t, W.join (i,t) ≠ (i,t) → W.mark (W.node (i,t))) := by
  obtain ⟨s,e,_⟩ := W.split_rows o sp off eq i
  refine ⟨s,?_,fun t h => ?_⟩
  · rw [W.join_eq,W.join_eq]
    change W.gap i ↔ ¬W.gap (W.next.symm i)
    constructor
    · intro g prev
      have side : W.kind (W.next.symm i) = k := by rw [← o.shore,Equiv.apply_symm_apply,s]
      have t := sp _ prev side
      rw [Equiv.apply_symm_apply] at t
      exact t.2 g
    exact fun n => e.resolve_right fun m => n ((W.split_cost o sp).2 eq _ m).1
  exact (W.split_rows o sp off eq _).2.1.resolve_left (mt (W.join_eq _).mpr h)

end Wiring

end
end PolygonDissection.Research.RowGraph
