import PolygonDissection.Research.RowGraph.TriangleRim
import PolygonDissection.Research.RowGraph.StandardDirections
import PolygonDissection.Research.RowGraph.Normalize

/-! # Three pieces cannot dissect a square to a triangle -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement RegularHull Aligned Conjugates Tiling
open scoped Classical BigOperators
noncomputable section

variable {H G : Set Plane} {L M : ℝ} {m n k : ℕ}

namespace Diagram
variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram H G P Q f)

/-- A host side longer than the entire opposite host must be cut. -/
theorem split_of_diameter (b : Equilateral G M)
    (small : ∀ x ∈ H, ∀ y ∈ H, sqDist x y < M^2) :
    ∀ s : Side D.s, s ∈ splitSides D.s D.hs := by
  intro s
  by_contra no
  obtain ⟨i,_,_,u⟩ := D.right.complete_side D.s D.hs no
  rw [← D.move i] at u
  obtain ⟨x,hx,e⟩ := u (right_mem_segment ..)
  obtain ⟨y,hy,t⟩ := u (left_mem_segment ..)
  have l := b.length _ _ (D.right.true_side D.s s.property)
  rw [← e,← t,(f i).preserves] at l
  have sq := Real.sq_sqrt (show 0 ≤ sqDist x y by unfold sqDist; positivity)
  rw [l] at sq
  exact (small _ (D.left.piece_subset i hx) _ (D.left.piece_subset i hy)).ne sq.symm

theorem split_budget (b : Equiangular G n)
    (split : ∀ s : Side D.s, s ∈ splitSides D.s D.hs) : n + 2 ≤ 2 * Fintype.card K := by
  have e := D.right.split_le D.s D.hs
  rw [Finset.eq_univ_of_forall split,Finset.card_univ,← Nat.card_eq_fintype_card,
    D.right.side_count,D.right.intrinsic_count,b.count] at e
  exact (Nat.add_le_add_right e 2).trans (D.right.mark_bound D.s D.count₂)

include D in
theorem square_triangle (a : Regular H 4 L) (b : Regular G 3 M)
    (A : RationalSides H) (B : RationalSides G)
    (small : ∀ x ∈ H, ∀ y ∈ H, sqDist x y < M^2) : 4 ≤ Fintype.card K := by
  have sp := D.split_of_diameter b.toEquilateral small
  have low := D.split_budget b.toEquiangular sp
  by_contra! h
  have three : Fintype.card K = 3 := by omega
  obtain ⟨out,vis,irr⟩ := D.fifth_separates a b (.inl rfl)
  let W := D.wiring a.pos
  have o := D.wiring_ordered a.toEquilateral b.toEquilateral
  have bounds := W.bounds_part o irr
  obtain ⟨U,tri⟩ := (D.triangle_cluster a.toEquiangular b.toEquiangular).1
  have E := D.triangle_equality a.pos a.toEquiangular b.toEquiangular three tri sp o bounds vis
  have same := D.same_order a.pos a.toEquiangular b.toEquiangular tri sp o bounds irr E
  obtain ⟨j,y⟩ := not_forall.mp E.mix
  apply D.return_obstruction a b A B out three _ ⟨j,not_not.mp y⟩ _ same
  · intro l
    exact or_iff_not_imp_left.mpr fun u => W.right_meets bounds E.right (W.in_right.mpr u)
  have c := W.odd_reserve E.circuits
  have t : W.rightOdd % 2 = 1 := E.odd
  change 0 < W.oddCycles
  omega

end Diagram

theorem triangle_square (p : 0 < M) (q : 0 < L)
    (d : CommonDissection SimplePolygon (triangle M) (square L) k) : 4 ≤ k := by
  obtain ⟨s,v,a⟩ := square_regular q
  obtain ⟨t,u,b⟩ := triangle_regular p
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection s t v u (swap_hosts d)
  have B : RationalSides (triangle M) := by
    rw [← standard_three]
    exact standard_rational (by decide) p
  rw [← Fintype.card_fin k]
  apply D.square_triangle a b (square_rational q) B
  have eq := D.area_eq a b
  push_cast at eq
  rw [slope_three,show Aligned.slope (Aligned.step 4) = 1 by simp [Aligned.slope],mul_one] at eq
  have root : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have wide : 2 * L^2 < M^2 := by linarith [mul_lt_mul_of_pos_right root (pow_pos p 2)]
  rintro x ⟨r,s,t,u⟩ y ⟨v,w,j,l⟩
  have f : (x.1 - y.1)^2 ≤ L^2 := sq_le_sq' (by linarith) (by linarith)
  have g : (x.2 - y.2)^2 ≤ L^2 := sq_le_sq' (by linarith) (by linarith)
  unfold sqDist
  linarith

end
end PolygonDissection.Research.RowGraph
