import PolygonDissection.LeafRawPlacement
import PolygonDissection.TargetSimpleSquare
import PolygonDissection.TargetSimpleTriangle
import PolygonDissection.ProblemNormalizationTransport

namespace PolygonDissection.LeafRawPair

open Set ProblemStatement TargetCornerOwnership LeafRawPlacement CommonEdgeOwners
noncomputable section

/-- A real normalized dissection supplies both raw arrangements on
the same three pieces and their actual rigid motions. -/
theorem exists_of_normalized
    (h : AtMostThree SimplePolygon (triangle unitAreaSide) (square 1)) :
    ∃ P : Fin 3 → Set Plane, ∃ f : Fin 3 → RigidMotion,
      ∃ t : Raw (withExterior (triangle unitAreaSide) P),
      ∃ s : Raw (withExterior (square 1) (fun i => (f i).toEquiv '' P i)),
      (∀ i, SimplePolygon (P i)) ∧
      (⋃ i, P i) = triangle unitAreaSide ∧
      (⋃ i, (f i).toEquiv '' P i) = square 1 ∧
      Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
      Pairwise (fun i j => Disjoint
        (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j))) ∧
      (∀ c : LeafRealAngleFiber.RealCorner
          (Q := withExterior (triangle unitAreaSide) P),
        LeafRealAngleFiber.realAngle s.data s.cornerEquivalence
          (LeafVDAngleBalance.intrinsicCongr f (fun _ => rfl) c) =
        LeafRealAngleFiber.realAngle t.data t.cornerEquivalence c) := by
  obtain ⟨n, hn, P, f, hp, ht, hs, hdt, hds⟩ := h
  have hn' := (corner_owners hn P f ht hs).1
  subst n
  let Q (i : Fin 3) := (f i).toEquiv '' P i
  have hq (i : Fin 3) : SimplePolygon (Q i) := by
    apply ProblemNormalization.simplePolygon_image (f i).toEquiv 1 one_ne_zero _ (hp i)
    intro a b
    rw [one_mul]
    exact (f i).preserves a b
  have hside : 0 < unitAreaSide := by
    unfold unitAreaSide
    exact div_pos (by norm_num) (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)))
  have htriangle := TargetSimpleTriangle.simple_triangle unitAreaSide hside
  obtain ⟨t⟩ := exists_raw (triangle unitAreaSide) P htriangle hp ht hdt
  have hsquare := TargetSimpleSquare.simple_unit_square
  obtain ⟨s⟩ := exists_raw (square 1) Q hsquare hq hs hds
  obtain ⟨hCt,hRt,_,_⟩ := withExterior_data (triangle unitAreaSide) P htriangle hp ht hdt
  obtain ⟨hCs,hRs,_,_⟩ := withExterior_data (square 1) Q hsquare hq hs hds
  exact ⟨P,f,t,s,hp,ht,hs,hdt,hds,t.angles_congruent s hCt hRt hCs hRs f (fun _ => rfl)⟩

end
end PolygonDissection.LeafRawPair

#print axioms PolygonDissection.LeafRawPair.exists_of_normalized
