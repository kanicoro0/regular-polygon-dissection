import PolygonDissection.InteriorScope
import Mathlib.Analysis.Normed.Operator.Banach

namespace PolygonDissection.InteriorScope
open Set ProblemStatement
noncomputable section

private theorem supporting_form (a b : Plane) :
    ∃ l : Plane →L[ℝ] ℝ, Function.Surjective l ∧ l b = l a := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  by_cases h : b.1 = a.1
  · exact ⟨X,fun t => ⟨(t,0),rfl⟩,h⟩
  · let m := (b.2-a.2)/(b.1-a.1)
    refine ⟨Y-m • X,fun t => ⟨(0,t),?_⟩,?_⟩
    · change t-m*0=t; ring
    · change b.2-m*b.1=a.2-m*a.1
      dsimp [m]
      field_simp [sub_ne_zero.mpr h]
      ring

/-- The core of a polygonal set is a finite union of compact convex
sets. The complementary open chambers need not be bounded. -/
private theorem chambers {P : Set Plane} (cl : IsClosed P) {n : ℕ}
    (a b : Fin n → Plane) (bd : frontier P = ⋃ i, segment ℝ (a i) (b i)) :
    ∃ C : (Fin n → Bool) → Set Plane,
      (∀ s, Convex ℝ (C s)) ∧
      core P = ⋃ s : {s // C s ⊆ interior P}, closure (C s) ∧
      closure Pᶜ = ⋃ s : {s // C s ⊆ Pᶜ}, closure (C s) := by
  classical
  choose l surj eq using fun i => supporting_form (a i) (b i)
  let side (i : Fin n) (s : Bool) : Set Plane :=
    if s then {x | l i x < l i (a i)} else {x | l i (a i) < l i x}
  let C (s : Fin n → Bool) := ⋂ i, side i (s i)
  have cv (s) : Convex ℝ (C s) := by
    apply convex_iInter
    intro i
    cases e : s i <;> simp only [side, Bool.false_eq_true, ↓reduceIte]
    · exact convex_halfSpace_gt (l i).toLinearMap.isLinear _
    · exact convex_halfSpace_lt (l i).toLinearMap.isLinear _
  have same (i) {z} (hz : z ∈ segment ℝ (a i) (b i)) : l i z = l i (a i) := by
    obtain ⟨u,v,_,_,hu,rfl⟩ := hz
    simp only [map_add, map_smul, eq, smul_eq_mul]
    rw [← add_mul, hu, one_mul]
  have dich (s) : C s ⊆ interior P ∨ C s ⊆ Pᶜ := by
    apply RegularClosedFromSectors.side_dichotomy P _ cl (cv s).isPreconnected
    apply disjoint_left.mpr
    intro z hz hf
    obtain ⟨i,hi⟩ := mem_iUnion.mp (bd ▸ hf)
    have ne := mem_iInter.mp hz i
    have eqv := same i hi
    cases e : s i <;> simp [side,e,eqv] at ne
  let D := ⋂ i, (l i) ⁻¹' ({l i (a i)} : Set ℝ)ᶜ
  have dense : Dense D := by
    apply dense_iInter_of_isOpen (fun i => isClosed_singleton.isOpen_compl.preimage (l i).continuous)
    intro i
    exact (dense_compl_singleton _).preimage ((l i).isOpenMap (surj i))
  have cover (x) (hx : x ∈ D) : ∃ s, x ∈ C s := by
    refine ⟨fun i => decide (l i x < l i (a i)), mem_iInter.mpr fun i => ?_⟩
    have ne : l i x ≠ l i (a i) := mem_iInter.mp hx i
    rcases lt_or_gt_of_ne ne with h | h <;> simp [side,h,not_lt_of_gt h]
  have decompose (U : Set Plane) (op : IsOpen U)
      (uniform : ∀ s, C s ⊆ U ∨ Disjoint (C s) U) :
      closure U = ⋃ s : {s // C s ⊆ U}, closure (C s) := by
    rw [← closure_iUnion_of_finite]
    apply Subset.antisymm
    · apply closure_minimal _ isClosed_closure
      apply (dense.open_subset_closure_inter op).trans
      apply closure_mono
      rintro x ⟨hu,hx⟩
      obtain ⟨s,hs⟩ := cover x hx
      rcases uniform s with inc | dis
      · exact mem_iUnion.mpr ⟨⟨s,inc⟩,hs⟩
      · exact (disjoint_left.mp dis hs hu).elim
    · exact closure_mono (iUnion_subset fun s => s.property)
  refine ⟨C,cv,decompose _ isOpen_interior (fun s => (dich s).imp_right fun out =>
    disjoint_left.mpr fun _ hx hi => out hx (interior_subset hi)),?_⟩
  exact decompose _ cl.isOpen_compl fun s => (dich s).symm.imp_right fun inn =>
    disjoint_left.mpr fun _ hx ho => ho (interior_subset (inn hx))

/-- A nonempty closed convex part of a segment is a segment, including
singletons. Take extrema in parameter space, so vertical edges work too. -/
theorem segment_clip (p q : Plane) (S : Set Plane) (closed : IsClosed S) (cv : Convex ℝ S)
    (hne : (segment ℝ p q ∩ S).Nonempty) :
    ∃ x y, segment ℝ p q ∩ S = segment ℝ x y := by
  let f := AffineMap.lineMap p q (k := ℝ)
  let T := Icc (0 : ℝ) 1 ∩ f ⁻¹' S
  have cont : Continuous f := by
    change Continuous (AffineMap.lineMap p q : ℝ → Plane)
    change Continuous (fun t : ℝ => AffineMap.lineMap p q t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have co : Convex ℝ T := (convex_Icc _ _).inter (cv.affine_preimage f)
  have cp : IsCompact T := isCompact_Icc.inter_right (closed.preimage cont)
  have im : f '' T = segment ℝ p q ∩ S := by
    rw [segment_eq_image_lineMap, ← image_inter_preimage]
  obtain ⟨x,hx,hmin⟩ := cp.exists_isMinOn (im ▸ hne).of_image (f := id) continuous_id.continuousOn
  obtain ⟨y,hy,hmax⟩ := cp.exists_isMaxOn ⟨x,hx⟩ (f := id) continuous_id.continuousOn
  have eqT : T = segment ℝ x y := by
    apply Subset.antisymm _ (co.segment_subset hx hy)
    intro t ht
    apply Icc_subset_segment
    exact ⟨hmin ht,hmax ht⟩
  exact ⟨f x,f y, by rw [← im,eqT,image_segment]⟩

/-- No finite-segment conclusion is inferred merely from inclusion in
the old frontier. Each pair of incident chamber closures clips an actual
input segment to a closed convex interval. -/
theorem polygonal_core {P : Set Plane} (cl : IsClosed P) (bd : PolygonalBoundary P) :
    PolygonalBoundary (core P) := by
  classical
  obtain ⟨n,a,b,boundary⟩ := bd
  obtain ⟨C,cv,inside,outside⟩ := chambers cl a b boundary
  let I := {s : Fin n → Bool // C s ⊆ interior P}
  let O := {s : Fin n → Bool // C s ⊆ Pᶜ}
  let cut (t : Fin n × I × O) := closure (C t.2.1) ∩ closure (C t.2.2)
  let part (t : Fin n × I × O) := segment ℝ (a t.1) (b t.1) ∩ cut t
  have front : frontier (core P) = core P ∩ closure Pᶜ := by
    rw [(show IsClosed (core P) from isClosed_closure).frontier_eq, core_interior cl, closure_compl]
    rfl
  have orig : frontier (core P) ⊆ frontier P := by
    rw [front,frontier_eq_closure_inter_closure]
    exact inter_subset_inter_left _ ((core_subset cl).trans subset_closure)
  let J := {t : Fin n × I × O // (part t).Nonempty}
  have pieces : frontier (core P) = ⋃ j : J, part j := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (boundary ▸ orig hx)
      rw [front,inside,outside] at hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx.1
      obtain ⟨t,ht⟩ := mem_iUnion.mp hx.2
      have mem : x ∈ part (i,s,t) := ⟨hi,hs,ht⟩
      exact mem_iUnion.mpr ⟨⟨_,x,mem⟩,mem⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      rw [front,inside,outside]
      exact ⟨mem_iUnion.mpr ⟨j.val.2.1,hj.2.1⟩,mem_iUnion.mpr ⟨j.val.2.2,hj.2.2⟩⟩
  have clip (j : J) : ∃ x y, part j = segment ℝ x y :=
    segment_clip _ _ _ (isClosed_closure.inter isClosed_closure)
      ((cv _).closure.inter (cv _).closure) j.property
  choose x y eq using clip
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,x ∘ e,y ∘ e,?_⟩
  rw [pieces]
  simp_rw [eq]
  exact (e.surjective.iUnion_comp (fun j => segment ℝ (x j) (y j))).symm

end
end PolygonDissection.InteriorScope
#print axioms PolygonDissection.InteriorScope.polygonal_core
