import PolygonDissection.Research.RowGraph.Circumcircle

/-! # Recognizing a regular polygon without assuming convexity -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafRawPlacement LeafProjectedArea LeafTrueEdges LeafRigidCorners
open CommonEdgeOwners EndpointGeometry RegularHull Aligned
open Equiv Equiv.Perm
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {H : Set Plane} {m : ℕ} {L : ℝ}

/-- Recover the intrinsic hypothesis of the dissection theorems. -/
theorem TurnBound.regular (h : TurnBound H m) (s : SimplePolygon H) (size : 3 ≤ m)
    (count : Nat.card {p // trueCorner H p} ≤ m) (a : Equilateral H L) :
    RowGraph.Regular H m L := by
  obtain ⟨c,b,hb,rfl,rfl⟩ := RegularHull.of_turnBound_le s size count h a
  exact RegularHull.regular c hb size

namespace RegularHull

theorem of_turns {X : Type*} (s : SimplePolygon H) (size : 3 ≤ m) (a : Equilateral H L)
    (σ : Equiv.Perm X) (z : X → Plane)
    (side : ∀ i, trueEdge H (z i) (z (σ i)))
    (turn : (∀ i, dir (vector (z (σ i)) (z (σ (σ i)))) =
        step m * dir (vector (z i) (z (σ i)))) ∨
      (∀ i, dir (vector (z (σ i)) (z (σ (σ i)))) =
        conj (step m) * dir (vector (z i) (z (σ i))))) (x : X) :
    ∃ c b : ℂ, b ≠ 0 ∧ sideLength b m = L ∧ H = polygon c b m := by
  rcases turn with plus|minus
  · refine canonical_of_sides s size a σ.symm z (fun i => ?_) (fun i => ?_) x
    · simpa only [Equiv.apply_symm_apply] using RegularHull.reverse (side (σ.symm i))
    have neg (j) : dir (vector (z j) (z (σ.symm j))) =
        -dir (vector (z (σ.symm j)) (z (σ (σ.symm j)))) := by
      rw [← dir_neg (vector_ne (side _).1),Equiv.apply_symm_apply,vector_diff,vector_diff,neg_sub]
    rw [neg (σ.symm i),neg i,mul_neg,neg_inj]
    have h := plus (σ.symm (σ.symm i))
    rw [Equiv.apply_symm_apply] at h
    rw [h,← mul_assoc,unit_cancel (u := step m) (rot_norm _),one_mul,Equiv.apply_symm_apply]
  exact canonical_of_sides s size a σ z side minus x

/-- Even a bound on the unsigned local turns is enough. The boundary
is read on the single piece of the trivial dissection. -/
theorem from_turnBound (s : SimplePolygon H) (size : 3 ≤ m)
    (count : Nat.card {p // trueCorner H p} = m)
    (bound : TurnBound H m) (a : Equilateral H L) :
    ∃ c b : ℂ, b ≠ 0 ∧ sideLength b m = L ∧ H = polygon c b m :=
  of_turnBound_le s size count.le bound a

theorem intrinsic (size : 3 ≤ m) :
    SimplePolygon H ∧ RowGraph.Regular H m L ↔
      ∃ c b : ℂ, b ≠ 0 ∧ sideLength b m = L ∧ H = polygon c b m := by
  refine ⟨fun ⟨s,a⟩ => from_turnBound s size a.count a.turnBound a.toEquilateral,?_⟩
  rintro ⟨c,b,hb,rfl,rfl⟩
  exact ⟨simple c hb size,regular c hb size⟩

end RegularHull

theorem Regular.convex (a : RowGraph.Regular H m L) (s : SimplePolygon H) : Convex ℝ H := by
  obtain ⟨c,b,_,_,rfl⟩ := (intrinsic a.size).mp ⟨s,a⟩
  exact RegularHull.convex c b m

end
end PolygonDissection.Research.RowGraph
