import PolygonDissection.OrientedArea

/-! Replace the fine/coarse list construction in the all-forest
area argument by a pointwise identity on the existing raw face
permutation. This is an alternative adapter for the existing
area invariant. No bound on the number of flat points. -/
namespace PolygonDissection.AreaSuccessorPrune
open scoped BigOperators
open OrientedArea

section Additive
variable {H M : Type*} [Fintype H] [AddCommGroup M]
variable (next : Equiv.Perm H) (stop : H → Bool)

/-- An ordinary additive telescope. The same occurrence type
appears in every sum, so no fine/coarse lists or permutations of
projected endpoint pairs need be constructed. -/
theorem sum_prune (A G : H → M)
    (hloc : ∀ a, A a = G a -
      (if stop (next a) then 0 else G (next a))) :
    (∑ a, A a) = ∑ a, if stop a then G a else 0 := by
  classical
  let F : H → M := fun a => if stop a then 0 else G a
  let B : H → M := fun a => if stop a then G a else 0
  have hs : (∑ a, G a) = (∑ a, B a)+(∑ a, F a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    cases h : stop a <;> simp [B,F,h]
  change (∑ a, A a) = ∑ a, B a
  calc
    _ = ∑ a, (G a-F (next a)) :=
      Finset.sum_congr rfl (fun a _ => hloc a)
    _ = (∑ a, G a)-(∑ a, F (next a)) := Finset.sum_sub_distrib
    _ = (∑ a, G a)-(∑ a, F a) := by rw [Equiv.sum_comp next F]
    _ = _ := by rw [hs,add_sub_cancel_right]

end Additive

section Area
variable {H K : Type*} [Fintype H] [Field K]
variable (next : Equiv.Perm H) (stop : H → Bool)
variable (p finish : H → Point K)

/-- The actual first-stop finish is supplied by the existing Run
first-return lemmas. Collinearity is needed AFTER scalar descent:
the original real collinearity alone is not enough. -/
theorem wedge_prune
    (hstop : ∀ a, stop (next a)=true → finish a=p (next a))
    (hflat : ∀ a, stop (next a)=false → finish a=finish (next a))
    (hcol : ∀ a, stop (next a)=false →
      wedge (delta (p (next a)) (p a)) (delta (finish a) (p a))=0) :
    (∑ a, wedge (p a) (p (next a))) =
      ∑ a, if stop a then wedge (p a) (finish a) else 0 := by
  apply sum_prune next stop
  intro a
  cases h : stop (next a)
  · have he := insert_difference (p a) (p (next a)) (finish a)
    rw [hcol a h] at he
    have hsum := sub_eq_zero.mp he
    simp only [h,Bool.false_eq_true,if_false]
    rw [← hflat a h]
    exact eq_sub_of_add_eq hsum
  · simp [h,hstop a h]

end Area
end PolygonDissection.AreaSuccessorPrune
