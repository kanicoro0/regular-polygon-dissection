import PolygonDissection.Research.RowGraph.DirectionBlocks
import PolygonDissection.Research.RowGraph.FreeArea
import PolygonDissection.Research.RowGraph.RationalTurns

/-! # An obstruction from actual three-piece directions -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement Aligned Conjugates EndpointGeometry
open scoped Classical Real ComplexConjugate
noncomputable section


theorem root_over {z : ℂ} (r : IsOfFinOrder z) : Diagram.over turnField z := by
  obtain ⟨d,h,e⟩ := r.exists_pow_eq_one
  letI : NeZero d := ⟨h.ne'⟩
  obtain ⟨i,_,rfl⟩ := (step_primitive h).eq_pow_of_pow_eq_one e
  rw [step_pow]
  have t : 2 * (i:ℝ) / d ∈ allowed turnField := by
    convert (allowed turnField).nsmul_mem (base_turn h) i using 1
    rw [nsmul_eq_mul];ring
  exact t

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
variable {m n : ℕ} {L M : ℝ} (a : Regular H m L) (b : Regular G n M)
local notation "N" => D.wiring a.pos
include a b

/-- An order-preserving return on the second rim, together with
one odd circuit, suffices for the direction obstruction. -/
theorem return_obstruction (A : RationalSides H) (B : RationalSides G)
    (outfield : M/L ∉ turnField) (three : Fintype.card K = 3)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true)
    (mix : ∃ l, ((N).part l).Both) (odd : 0 < (N).oddCycles)
    (ord : (N).SameOrder true) : False := by
  obtain ⟨r,h⟩ := D.rational_of_passage a.pos A B three out mix odd ord
  apply outfield
  exact D.ratio_mem (fun i => root_over (r i)) (fun x e => root_over (h x e)) a b
    (base_turn (by have := a.size;omega)) (base_turn (by have := b.size;omega))

/-- A criterion requiring only one order-preserving right rim pair.
All graphs, overlaps and orientation data are derived from D. -/
theorem direction_obstruction (A : RationalSides H) (B : RationalSides G)
    (outfield : M/L ∉ turnField) (three : Fintype.card K = 3)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true)
    (mix : ∃ l, ((N).part l).Both) (odd : 0 < (N).oddCycles)
    {i j} (hi : (N).kind i = true) (hj : (N).kind j = true)
    (ei : (N).join (i,false) = (i,false)) (ej : (N).join (j,false) = (j,false))
    (match' : (N).move (i,false) = (j,false)) : False :=
  D.return_obstruction a b A B outfield three out mix odd
    ⟨i,j,false,hi,hj,⟨_,ei⟩,⟨_,ej⟩,.inl match'⟩

end Diagram

end
end PolygonDissection.Research.RowGraph
