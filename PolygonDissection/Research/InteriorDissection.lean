import PolygonDissection.Research.RegularDissection
import PolygonDissection.Research.Filling.Coarsen
import PolygonDissection.Research.Filling.Atomize

/-! # At most three pieces with connected interiors

Each piece may have holes and zero-width appendages. The last
statements also permit open and mixed boundary conventions, and
count connected components of interiors before taking closures.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement RegularHull
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G)
    (a : Regular H m L) (b : Regular G n M)
include p q a b

theorem no_three_regular_interior (ne : m ≠ n) :
    ¬ AtMostThree InteriorConnectedPolygon H G :=
  fun d => no_three_regular p q a b ne (Filling.reduce p q d)

theorem regular_polygon_four_interior (ne : m ≠ n)
    (d : CommonDissection InteriorConnectedPolygon H G k) : 4 ≤ k :=
  le_of_not_gt fun h => no_three_regular_interior p q a b ne ⟨k,by omega,d⟩

theorem small_regular_congruent_interior
    (d : AtMostThree InteriorConnectedPolygon H G) : m = n ∧ L = M ∧ RigidImage H G :=
  small_regular_congruent p q a b (Filling.reduce p q d)

/-- The lower bound and its converse, including unequal scales
at the same number of sides. -/
theorem small_regular_iff : AtMostThree SimplePolygon H G ↔ m = n ∧ L = M := by
  refine ⟨fun d => (small_regular_congruent p q a b d).imp_right And.left,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨1,by decide,Filling.one_piece p (regular_congruent p q a b)⟩

theorem small_regular_iff_interior :
    AtMostThree InteriorConnectedPolygon H G ↔ m = n ∧ L = M :=
  (Filling.at_most_iff p q (n := 3) le_rfl).trans (small_regular_iff p q a b)

omit p q a b in
/-- The input is just two centres, nonzero radius vectors and different
side counts of at least three. -/
theorem RegularHull.no_three_interior {c d x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n) :
    ¬ AtMostThree InteriorConnectedPolygon (polygon c x m) (polygon d y n) :=
  no_three_regular_interior (simple c hx hm) (simple d hy hn)
    (regular c hx hm) (regular d hy hn) ne

/-- Finite segment covers suffice. The count refers to connected
components of interiors, not the number of piece labels. The
finiteness of each component type is proved in `Filling.components_finite`. -/
theorem regular_components {ι : Type*} [Fintype ι] {P : ι → Set Plane}
    (ne : m ≠ n) (f : ι → RigidMotion)
    (seg : ∀ i, Filling.SegmentCover (frontier (P i)))
    (left : (⋃ i, P i) = H) (right : (⋃ i, (f i).toEquiv '' P i) = G)
    (dis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (moved : Pairwise (fun i j =>
      Disjoint (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j)))) :
    4 ≤ ∑ i, Nat.card (ConnectedComponents (interior (P i))) :=
  regular_polygon_four_interior p q a b ne
    (Filling.atomize p q f seg left right dis moved)

/-- A piece can include or exclude any part of its boundary. It need
not be closed and may even have empty interior. -/
theorem regular_polygon_four_of_preconnected (ne : m ≠ n)
    (d : CommonDissection (fun A => Filling.SegmentCover (frontier A) ∧
      IsPreconnected (interior A)) H G k) : 4 ≤ k := by
  obtain ⟨_,h,c⟩ := Filling.reduce_components p q d
  exact (regular_polygon_four_interior p q a b ne c).trans h

omit p q a b in
theorem RegularHull.no_three_of_preconnected {c d x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n) :
    ¬ AtMostThree (fun A => Filling.SegmentCover (frontier A) ∧ IsPreconnected (interior A))
        (polygon c x m) (polygon d y n) := by
  rintro ⟨k,h,e⟩
  have := regular_polygon_four_of_preconnected (simple c hx hm) (simple d hy hn)
    (regular c hx hm) (regular d hy hn) ne e
  omega

end
end PolygonDissection.Research.RowGraph
