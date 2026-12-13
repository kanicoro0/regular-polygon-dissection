import PolygonDissection.OrientedArea

/-! Congruence of a projected face uses the cyclic endpoint
permutation. Translation contributes an exact finite difference. -/
namespace PolygonDissection.ProjectedCyclicCongruence

open OrientedArea
open scoped BigOperators

variable {K : Type*} [Field K]
variable {X : Type*} [Fintype X]

theorem sum_wedge_affine (next : Equiv.Perm X) (p : X → Point K)
    (a b c d : K) (h : Point K) :
    (∑ x, wedge (affine a b c d h (p x)) (affine a b c d h (p (next x)))) =
      (a*d-b*c) * (∑ x, wedge (p x) (p (next x))) := by
  simp_rw [wedge_affine]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  let term (x : X) := wedge h (linear a b c d (p x))
  change (∑ x, (a*d-b*c)*wedge (p x) (p (next x))) +
    (∑ x, term (next x)) - (∑ x, term x) = _
  rw [Equiv.sum_comp next term, add_sub_cancel_right, Finset.mul_sum]

/-- The two endpoint orders must match the sign of the determinant
on the entire face. The edge equivalence can be the actual C map. -/
theorem signed_congruent_sum {Y : Type*} [Fintype Y]
    (next : Equiv.Perm X) (edges : X ≃ Y) (p : X → Point K)
    (q r : Y → Point K) (a b c d : K) (h : Point K) (reflected : Bool)
    (hdet : a*d-b*c = if reflected then -1 else 1)
    (hend : ∀ x, (q (edges x),r (edges x)) =
      if reflected then (affine a b c d h (p (next x)), affine a b c d h (p x))
      else (affine a b c d h (p x), affine a b c d h (p (next x)))) :
    (∑ y, wedge (q y) (r y)) = ∑ x, wedge (p x) (p (next x)) := by
  rw [← Equiv.sum_comp edges (fun y => wedge (q y) (r y))]
  have hw (x : X) :
      wedge (q (edges x)) (r (edges x)) =
        (if reflected then -1 else 1) *
          wedge (affine a b c d h (p x)) (affine a b c d h (p (next x))) := by
    have he := congrArg (fun z : Point K × Point K => wedge z.1 z.2) (hend x)
    cases reflected
    · simpa using he
    · simp only [if_true, neg_one_mul] at he ⊢
      exact he.trans (wedge_swap _ _)
  change (∑ x, wedge (q (edges x)) (r (edges x))) = _
  simp_rw [hw]
  rw [← Finset.mul_sum, sum_wedge_affine next p, hdet]
  cases reflected <;> simp

end PolygonDissection.ProjectedCyclicCongruence

#print axioms PolygonDissection.ProjectedCyclicCongruence.signed_congruent_sum
