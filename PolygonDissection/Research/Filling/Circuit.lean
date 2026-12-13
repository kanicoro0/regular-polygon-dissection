import PolygonDissection.Research.Filling.Trace
import PolygonDissection.InteriorScopeCircuit
import PolygonDissection.Research.RowGraph.Sight

/-! # A boundary graph with two domains is a simple circuit -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope RowGraph.Secant
open scoped Classical
noncomputable section

/-- It suffices that one nondegenerate edge be disjoint from
the others in its relative interior. -/
theorem separates {n : ℕ} (p : Fin n → Plane) (i : Fin n)
    (ne : p i ≠ p (next i))
    (alone : ∀ j, j ≠ i → ∀ x ∈ edge p i ∩ edge p j, x = p i ∨ x = p (next i)) :
    ¬ IsPreconnected (⋃ j, edge p j)ᶜ := by
  let e := Complex.equivRealProdCLM.symm
  let f := e.toLinearEquiv.toLinearMap.toAffineMap
  have inj : Function.Injective f := e.injective
  let q := f ∘ p
  have eq (j : Fin n) : f '' edge p j = segment ℝ (q j) (q (finRotate n j)) := by
    rw [SimplePolygonLocal.rotate_eq_next]
    exact image_segment ℝ f _ _
  intro conn
  have sep : IsPreconnected (RowGraph.Secant.trace (finRotate n) q)ᶜ := by
    have ck := conn.image f (show Continuous f from e.continuous).continuousOn
    rw [show f '' (⋃ j, edge p j)ᶜ = (f '' (⋃ j, edge p j))ᶜ from
      e.toEquiv.image_compl _,image_iUnion] at ck
    simp_rw [eq] at ck
    exact ck
  obtain ⟨z,m⟩ : (openSegment ℝ (p i) (p (next i))).Nonempty :=
    ⟨_,1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have g : f z ∈ openSegment ℝ (q i) (q (finRotate n i)) := by
    rw [SimplePolygonLocal.rotate_eq_next]
    unfold q
    rw [Function.comp_apply,Function.comp_apply,← image_openSegment]
    exact mem_image_of_mem f m
  refine exposed _ _ i (by rw [SimplePolygonLocal.rotate_eq_next]; exact inj.ne ne) g ?_ sep
  intro j h t
  rw [← eq,inj.mem_set_image] at t
  rcases alone j h z ⟨openSegment_subset_segment ℝ _ _ m,t⟩ with rfl|rfl
  · exact ne (left_mem_openSegment_iff.mp m)
  exact ne (right_mem_openSegment_iff.mp m)

/-- With one interior and one exterior domain, *any* circuit in
the embedded boundary graph gives the whole frontier. Boundedness
is not required. -/
theorem circuit_boundary {A : Set Plane} (reg : core A = A)
    (inside : IsConnected (interior A)) (outside : IsConnected Aᶜ)
    (D : SegmentGraph (frontier A)) : SimpleBoundary A := by
  have closed : IsClosed A := reg ▸ (show IsClosed (core A) from isClosed_closure)
  have fr : (frontier A).Nonempty := nonempty_frontier_iff.mpr
    ⟨inside.nonempty.mono interior_subset,nonempty_compl.mp outside.nonempty⟩
  obtain ⟨x,m⟩ := fr
  have start : Nonempty ↥D.verts := by
    rcases D.support.subset m with p|p
    · exact ⟨⟨x,p⟩⟩
    obtain ⟨p,_⟩ := mem_iUnion.mp p
    exact ⟨p⟩
  obtain ⟨n,h,w,inj,adj⟩ := finite_circuit D.graph start.some (other_neighbor reg D)
  let p (i : Fin n) := (w i).val
  have sub : (⋃ i, edge p i) ⊆ frontier A := iUnion_subset fun i y v =>
    D.support.symm.subset (Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr
      ⟨_,mem_iUnion.mpr ⟨adj i,v⟩⟩⟩))
  have meet (i j) (ne : i ≠ j) (z) (m : z ∈ edge p i ∩ edge p j) :
      (z = p i ∨ z = p (next i)) ∧ (z = p j ∨ z = p (next j)) := by
    rcases D.embedded (adj i) (adj j) z m with e|e|e
    · exact (ne (inj e.1)).elim
    · exact (SimplePolygonLocal.next_next_ne_self h i
        ((congrArg next (inj e.2)).trans (inj e.1).symm)).elim
    exact e
  let i : Fin n := ⟨0,by omega⟩
  have sep := separates p i (fun e => (adj i).ne (Subtype.ext e))
    (fun j t y m => (meet i j t.symm y m).1)
  exact ⟨n,h,p,Subtype.val_injective.comp inj,
    (minimal_separator closed reg inside.2 outside.2 sub sep).symm,meet⟩

end
end PolygonDissection.Research.Filling
