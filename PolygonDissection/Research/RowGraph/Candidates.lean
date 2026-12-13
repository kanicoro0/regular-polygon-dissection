import PolygonDissection.Research.RowGraph.FewContacts

/-! # Reduction to three pairs using only the number of boundary changes

The general lower bound first forces both counts below seven.
At equality with the angle term strictly larger than the common
divisor, both counts would have to be five. This avoids *all*
diagonal or diameter estimates for pentagons.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement
open scoped Classical
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}

/-- The numerical part of the reduction, stated for the smaller side first. -/
theorem candidates_of_small (hm : 3 ≤ m) (lt : m < n)
    (h : m+n+6 ≤ 4*3 + W m n)
    (strict : m.gcd n < W m n → max m n ≤ 6 → m+n+6 < 4*3 + W m n) :
    (m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 6) := by
  have hn : 3 ≤ n := by omega
  have cap := (each_side_le (k := 3) hm hn h).2
  have small : n ≤ 6 := by
    by_contra! big
    have an : A n ≤ 2 := by have := A_cases hn; omega
    have am : A m ≤ m-2 := Nat.gcd_le_left _ (by omega)
    have gc : m.gcd n ≤ m := Nat.gcd_le_left _ (by omega)
    unfold W at h
    omega
  by_cases five : n = 5
  · subst n
    rcases (show m = 3 ∨ m = 4 by omega) with rfl|rfl <;>
      exact (not_lt_of_ge (by decide) (strict (by decide) (by decide))).elim
  by_cases pent : m = 5
  · have hex : n = 6 := by omega
    subst m n
    exact (not_lt_of_ge (by decide) (strict (by decide) (by decide))).elim
  omega

namespace Diagram
variable {K : Type*} [Fintype K] {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
variable (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
include D a b

include ne in
theorem strict_small (win : m.gcd n < W m n) (small : max m n ≤ 6) :
    m+n+6 < 4 * Fintype.card K + W m n := by
  have le := D.bound a b ne
  have room := D.room_at_equality a b ne win
  omega

/-- One actual pair of placements, with an arbitrary finite owner type. -/
theorem three_candidates (lt : m < n) (hk : Fintype.card K ≤ 3) :
    Fintype.card K = 3 ∧ ((m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 6)) := by
  have eq := hk.antisymm (D.three a b lt.ne)
  have le := D.bound a b lt.ne
  exact ⟨eq,candidates_of_small a.size lt (by omega)
    (fun win small => by rw [← eq];exact D.strict_small a b lt.ne win small)⟩

end Diagram

variable (p : SimplePolygon H) (q : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)
    (a : Regular H m L) (b : Regular G n M)
include p q u v a b

theorem regular_polygon_three (ne : m ≠ n) (d : CommonDissection SimplePolygon H G k) :
    3 ≤ k ∧ max m n + 4 ≤ 4*k := by
  have h := regular_polygon_bound p q u v a b ne d
  have e := each_side_le a.size b.size h
  exact ⟨needs_three a.size b.size ne h,by omega⟩

theorem regular_polygon_candidates (lt : m < n) (hk : k ≤ 3)
    (d : CommonDissection SimplePolygon H G k) :
    k = 3 ∧ ((m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 6)) := by
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection p q u v d
  simpa only [Fintype.card_fin] using D.three_candidates a b lt (by simpa using hk)

end
end PolygonDissection.Research.RowGraph
