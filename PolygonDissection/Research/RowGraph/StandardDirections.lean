import PolygonDissection.Research.RowGraph.DirectionArea
import PolygonDissection.Research.RowGraph.Standard

/-! # Directions and separation for a square and a three- or six-sided host -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement Aligned Conjugates EndpointGeometry
open scoped Classical Real ComplexConjugate
noncomputable section

namespace RegularHull
variable {m : ℕ} {L : ℝ}

theorem standard_rational (h : 3 ≤ m) (p : 0 < L) : RationalSides (standard m L) := by
  have nz := forward_step h
  let a := radius m L
  have ha : a ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') nz
  have e (i : Fin m) : IsOfFinOrder (dir (vector (vertex (-a) a m i)
      (vertex (-a) a m (ProblemStatement.next i)))) := by
    have t : 0 < m := Nat.zero_lt_of_lt i.isLt
    have r : IsOfFinOrder (step m ^ i.val) :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,t,(step_primitive t).pow_eq_one⟩).pow
    apply Eq.mp _ r
    apply congrArg IsOfFinOrder
    symm
    apply dir_of_eq p (unit_power _ _)
    rw [vector_diff,vertex,vertex,coord_pt,coord_pt,add_sub_add_left_eq_sub,radial_next,
      ← mul_sub_one,radial,mul_right_comm,show a * (step m - 1) = L from div_mul_cancel₀ _ nz]
  intro x y edge
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adjacent _ ha h _ _).mp edge
  · exact e i
  rw [vector_reverse,dir_neg (vector_ne edge.1.symm),Phase.root_minus]
  exact e i

theorem square_rational (p : 0 < L) : RationalSides (square L) := by
  rw [← standard_four p.le]
  exact standard_rational (by decide) p

end RegularHull

/-- The fifth power fixes a fourth root and exchanges the two
nonreal directions on the third and sixth roots. The square
of the area-forced ratio would have opposite signs. -/
theorem Diagram.fifth_separates {K : Type*} [Fintype K] {P Q : K → Set Plane}
    {f : K → RigidMotion} {H G : Set Plane} {L M : ℝ} {n : ℕ} (D : Diagram H G P Q f)
    (a : Regular H 4 L) (b : Regular G n M) (size : n = 3 ∨ n = 6) :
    M/L ∉ turnField ∧ D.Visible ∧ Irrational (M/L) := by
  have out : M/L ∉ turnField := by
    refine turn_separation (s := 5) a.size b.size ?_ ?_
      (Conjugates.normalize a.pos (D.area_eq a b))
    · rcases size with rfl|rfl <;> decide
    rcases size with rfl|rfl <;> unfold UnitSigns.Upper <;> decide
  refine ⟨out,D.visible_of_separation a b (base_turn (by decide))
    (base_turn (by have := b.size;omega)) out,?_⟩
  rintro ⟨q,h⟩
  exact out (h ▸ SubfieldClass.ratCast_mem turnField q)

end
end PolygonDissection.Research.RowGraph
