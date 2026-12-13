import PolygonDissection.Research.InteriorDissection
import PolygonDissection.Research.Filling.Essential

/-! # Dissections up to sets of area zero

The same lower bound applies to the number of interior components
after regularization. Among all polygonal representatives of the
labels up to null sets, this count is the smallest possible
(`Filling.SegmentCover.minimal`). No measurability assumption on
the choice of boundary points is needed.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement InteriorScope MeasureTheory
noncomputable section

variable {H G : Set Plane} {m n : ℕ} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G)
    (a : Regular H m L) (b : Regular G n M)
    {ι : Type*} [Fintype ι] {P : ι → Set Plane} (f : ι → RigidMotion)
    (seg : ∀ i, Filling.SegmentCover (frontier (P i)))
    (left : (⋃ i, P i) =ᵐ[volume] H) (right : (⋃ i, (f i).toEquiv '' P i) =ᵐ[volume] G)
    (dis : Pairwise (fun i j => AEDisjoint volume (P i) (P j)))
    (moved : Pairwise (fun i j =>
      AEDisjoint volume ((f i).toEquiv '' P i) ((f j).toEquiv '' P j)))
include p q a b f seg left right dis moved

theorem regular_components_ae (ne : m ≠ n) :
    4 ≤ ∑ i, Nat.card (ConnectedComponents (interior (core (P i)))) :=
  regular_polygon_four_interior p q a b ne
    (Filling.atomize_core p q f seg left right dis moved)

theorem small_regular_congruent_ae
    (few : ∑ i, Nat.card (ConnectedComponents (interior (core (P i)))) ≤ 3) :
    m = n ∧ L = M ∧ RigidImage H G :=
  small_regular_congruent_interior p q a b
    ⟨_,few,Filling.atomize_core p q f seg left right dis moved⟩

/-- Only the interiors of the regularized pieces must be
preconnected. Empty pieces are allowed. -/
theorem regular_polygon_four_ae (ne : m ≠ n)
    (conn : ∀ i, IsPreconnected (interior (core (P i)))) : 4 ≤ Fintype.card ι := by
  apply (regular_components_ae p q a b f seg left right dis moved ne).trans
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun i => Nat.card (ConnectedComponents (interior (core (P i))))) 1
    (fun i _ => Filling.component_le_one (conn i))

end
end PolygonDissection.Research.RowGraph
