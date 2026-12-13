import PolygonDissection.Research.MeasureDissection
import PolygonDissection.Research.TriangleSquare

/-! Scope and boundary tests for the actual-dissection results. -/
namespace ThreePieceChecks
open PolygonDissection PolygonDissection.Research
open RowGraph RowGraph.RegularHull ProblemStatement InteriorScope
open Set MeasureTheory
open scoped Classical
noncomputable section

/-- No reference angle or scale for either polygon. Reverse the order
of the original residual pairs, including pieces with holes. -/
theorem reversed {c d x y : ℂ} (a : x ≠ 0) (b : y ≠ 0) :
    ¬ AtMostThree InteriorConnectedPolygon (polygon c x 6) (polygon d y 3) ∧
    ¬ AtMostThree SimplePolygon (polygon c x 6) (polygon d y 4) :=
  ⟨RegularHull.no_three_interior a b (by decide) (by decide) (by decide),
    RegularHull.no_three a b (by decide) (by decide) (by decide)⟩

/-- For equal side counts both directions of the classification are
needed. Arbitrary independent translations and rotations are allowed. -/
theorem same_count {c d x y : ℂ} {m : ℕ} (a : x ≠ 0) (b : y ≠ 0) (h : 3 ≤ m) :
    AtMostThree InteriorConnectedPolygon (polygon c x m) (polygon d y m) ↔ ‖x‖ = ‖y‖ := by
  rw [small_regular_iff_interior (simple c a h) (simple d b h) (regular c a h) (regular d b h)]
  simp only [sideLength,true_and]
  have t : 0 < ‖Aligned.step m - 1‖ := norm_pos_iff.mpr (forward_step h)
  exact mul_left_inj' t.ne'

theorem nonvacant : AtMostThree SimplePolygon (polygon 0 1 6) (polygon 3 Complex.I 6) := by
  have h := small_regular_iff (simple 0 one_ne_zero (by decide : 3 ≤ 6))
    (simple 3 Complex.I_ne_zero (by decide : 3 ≤ 6))
    (regular 0 one_ne_zero (by decide)) (regular 3 Complex.I_ne_zero (by decide))
  exact h.mpr ⟨rfl,by simp [sideLength]⟩

theorem same_count_wrong_scale :
    ¬ AtMostThree InteriorConnectedPolygon (polygon 0 1 6) (polygon 0 2 6) := by
  rw [same_count one_ne_zero (by norm_num) (by decide)]
  norm_num

/-- A closed square with a zero-width slit through its middle.
It has disconnected interior even though the regularized
representative is a single square. -/
def slit : Set Plane := square 1 ∩ {x | x.1 ≠ 1/2}

theorem slit_open : IsOpen {x : Plane | x.1 ≠ 1/2} :=
  isOpen_ne_fun continuous_fst continuous_const

theorem slit_interior :
    interior slit = (Ioo 0 1 ×ˢ Ioo 0 1) ∩ {x : Plane | x.1 ≠ 1/2} := by
  rw [slit,interior_inter,slit_open.interior_eq,TargetSimpleSquare.square_eq_prod,interior_prod_eq,
    interior_Icc]

theorem disconnected : ¬ IsPreconnected (interior slit) := by
  intro h
  rw [slit_interior] at h
  let u : Set Plane := {x | x.1 < 1/2}
  let v : Set Plane := {x | 1/2 < x.1}
  obtain ⟨x,_,(l : x.1 < 1/2),(r : 1/2 < x.1)⟩ :=
    h u v (isOpen_lt continuous_fst continuous_const) (isOpen_lt continuous_const continuous_fst)
      (fun _ p => lt_or_gt_of_ne p.2)
      ⟨(1/4,1/2),by norm_num [u,Set.mem_Ioo]⟩ ⟨(3/4,1/2),by norm_num [v,Set.mem_Ioo]⟩
  exact (lt_asymm l r)

theorem slit_cover : Filling.SegmentCover (frontier slit) := by
  have s := TargetSimpleSquare.simple_unit_square
  obtain ⟨n,a,b,c⟩ := Filling.of_boundary (Filling.interior_piece s).1.2.2.2
  refine ⟨n+1,Fin.cons (1/2,0) a,Fin.cons (1/2,1) b,?_⟩
  intro p hp
  have w : p ∈ square 1 := closure_minimal (show slit ⊆ square 1 from inter_subset_left)
    s.1.isClosed hp.1
  by_cases k : p.1 = 1/2
  · apply mem_iUnion.mpr
    refine ⟨0,1-p.2,p.2,sub_nonneg.mpr w.2.2.2,w.2.2.1,sub_add_cancel ..,?_⟩
    ext <;> simp [k]
    ring
  have x : p ∈ frontier (square 1) := by
    refine ⟨subset_closure w,fun h => hp.2 ?_⟩
    rw [slit,interior_inter,slit_open.interior_eq]
    exact ⟨h,k⟩
  obtain ⟨i,r⟩ := mem_iUnion.mp (c x)
  exact mem_iUnion.mpr ⟨i.succ,by simpa only [Fin.cons_succ] using r⟩

theorem slit_closed_up : core slit = square 1 ∧ IsConnected (interior (core slit)) := by
  have s := TargetSimpleSquare.simple_unit_square
  have c := Filling.of_boundary (Filling.interior_piece s).1.2.2.2
  have e : slit =ᵐ[volume] square 1 := by
    have a : ∀ᵐ p ∂volume, p ∉ frontier slit := by simpa [ae_iff] using slit_cover.null
    have g : Dense {x : Plane | x.1 ≠ 1/2} :=
      (dense_compl_singleton _).preimage (isOpenMap_fst (X := ℝ) (Y := ℝ))
    have sub : square 1 ⊆ closure slit := by
      apply (SimplePolygonLocal.simple_polygon_regular_closed _ s).symm.subset.trans
      exact closure_minimal ((g.open_subset_closure_inter isOpen_interior).trans
        (closure_mono (inter_subset_inter_left _ interior_subset))) isClosed_closure
    filter_upwards [a] with p n
    exact propext ⟨fun h => h.1,fun h => interior_subset (Classical.byContradiction fun t => n ⟨sub h,t⟩)⟩
  have h := ((slit_cover.same_core c).mpr e).trans (SimplePolygonLocal.simple_polygon_regular_closed _ s)
  rw [h]
  exact ⟨rfl,Filling.inside s⟩

/-- The lower bound in the almost-everywhere problem uses the
right-hand count. A zero-width deletion really can double the raw count. -/
theorem slit_counts : Nat.card (ConnectedComponents (interior slit)) = 2 ∧
    Nat.card (ConnectedComponents (interior (core slit))) = 1 := by
  have nt : Nontrivial (ConnectedComponents (interior slit)) := by
    rcases subsingleton_or_nontrivial (ConnectedComponents (interior slit)) with s|n
    · apply False.elim
      apply disconnected
      apply isPreconnected_iff_preconnectedSpace.mpr
      apply preconnectedSpace_iff_connectedComponent.mpr
      intro x
      exact eq_univ_of_forall fun y => ConnectedComponents.coe_eq_coe'.mp
        (s.elim (ConnectedComponents.mk y) (ConnectedComponents.mk x))
    exact n
  have fin := Filling.components_finite (isOpen_interior (s := slit))
    (slit_cover.mono frontier_interior_subset)
  have lower := Finite.one_lt_card_iff_nontrivial.mpr nt
  let halves (b : Bool) : Set Plane :=
    (if b then Ioo 0 (1/2) else Ioo (1/2) 1) ×ˢ Ioo 0 1
  have both : (⋃ b, halves b) = interior slit := by
    ext x
    simp [halves,slit_interior,Set.mem_Ioo,-one_div]
    constructor
    · rintro ⟨⟨a,b⟩|⟨a,b⟩,q⟩ <;> exact ⟨⟨⟨by linarith,by linarith⟩,q⟩,by linarith⟩
    rintro ⟨⟨⟨a,b⟩,q⟩,e⟩
    rcases lt_or_gt_of_ne e with h|h
    · exact ⟨.inr ⟨a,h⟩,q⟩
    exact ⟨.inl ⟨h,b⟩,q⟩
  obtain ⟨f,inj,_⟩ := Filling.components_embed isOpen_interior halves
    (fun b => ⟨by
      cases b <;> exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected,
      (subset_iUnion halves b).trans both.subset⟩) (by rw [both];exact subset_closure)
  have upper := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at upper
  refine ⟨by omega,?_⟩
  have c := slit_closed_up.2
  have u := Filling.component_le_one c.2
  obtain ⟨z,hz⟩ := c.nonempty
  have l : 0 < Nat.card (ConnectedComponents (interior (core slit))) :=
    Nat.card_pos_iff.mpr ⟨⟨ConnectedComponents.mk ⟨z,hz⟩⟩,Filling.components_finite isOpen_interior
      (slit_cover.core_frontier.mono frontier_interior_subset)⟩
  omega

#print axioms reversed
#print axioms same_count
#print axioms nonvacant
#print axioms same_count_wrong_scale
#print axioms disconnected
#print axioms slit_cover
#print axioms slit_closed_up
#print axioms slit_counts

end
end ThreePieceChecks
