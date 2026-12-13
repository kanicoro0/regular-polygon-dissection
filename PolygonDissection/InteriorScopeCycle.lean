import PolygonDissection.InteriorScope
import PolygonDissection.RayParityPlane
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Field.ZMod

namespace PolygonDissection.InteriorScope
open Set ProblemStatement LocalPolygonGeometry GeometricSubdivision RayParityPlane RayParityAlgebra
noncomputable section

/-- A nonzero mod-two circulation separates at any isolated midpoint of
an edge with nonzero coefficient. No regularity or owner data are used. -/
theorem even_separates {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (c : ℝ) (pt : V → Plane) (u v : E → V) (w : E → ZMod 2)
    (ord : ∀ e, shearX c (pt (u e)) < shearX c (pt (v e)))
    (even : ∀ x, incidence u v w x = 0) (e : E) (nonzero : w e ≠ 0)
    (isolated : ∀ d, d ≠ e → edgePoint (pt (u e)) (pt (v e)) (1/2) ∉
      edgeSet (pt (u d)) (pt (v d))) :
    ¬ IsPreconnected (⋃ d, edgeSet (pt (u d)) (pt (v d)))ᶜ := by
  let edge (d : E) := edgeSet (pt (u d)) (pt (v d))
  let D := (⋃ d, edge d)ᶜ
  let p := edgePoint (pt (u e)) (pt (v e)) (1/2)
  let N := (⋃ d : {j // j ≠ e}, edge d)ᶜ
  have hp : p ∈ N := fun h => by
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    exact isolated _ d.property hd
  have op : IsOpen N := (isClosed_iUnion_of_finite fun d => edgeSet_isClosed _ _).isOpen_compl
  obtain ⟨t,ht,hm,hp',cross⟩ := midpoint_cross c pt u v w ord e p rfl isolated N op hp
  have center : p ∈ edge e := ⟨1/2, ⟨by norm_num,by norm_num⟩, rfl⟩
  have off (s : ℝ) (hs : s ≠ 0) (hn : transverse c p s ∈ N) : transverse c p s ∈ D := by
    intro h
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    by_cases eq : d = e
    · subst d
      have h1 := ((mem_edge_iff c _ _ _ (ord e)).mp hd).2.2
      have h2 := ((mem_edge_iff c _ _ _ (ord e)).mp center).2.2
      rw [transverse_shearX, ← h2] at h1
      change p.2 + s = p.2 at h1
      exact hs (by linarith)
    · exact hn (mem_iUnion.mpr ⟨⟨d,eq⟩,hd⟩)
  intro connected
  letI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp connected
  have lc : IsLocallyConstant (fun x : D => planeValue c pt u v w x.val) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    obtain ⟨U,ho,hx,hu⟩ := plane_value_locally_constant c pt u v w ord even x.val
      (fun d hd => x.property (mem_iUnion.mpr ⟨d,hd⟩))
    exact ⟨Subtype.val ⁻¹' U,ho.preimage continuous_subtype_val,hx,fun y hy => hu _ hy⟩
  have eq := lc.apply_eq_of_preconnectedSpace ⟨_,off (-t) (neg_ne_zero.mpr ht.ne') hm⟩
    ⟨_,off t ht.ne' hp'⟩
  exact nonzero (cross ▸ sub_eq_zero.mpr eq)

theorem cycle_separates {n : ℕ} (hn : 3 ≤ n) (pt : Fin n → Plane)
    (inj : Function.Injective pt)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ edge pt i ∩ edge pt j,
      (x = pt i ∨ x = pt (next i)) ∧ (x = pt j ∨ x = pt (next j))) :
    ¬ IsPreconnected (⋃ i, edge pt i)ᶜ := by
  classical
  have neq (i : Fin n) : pt i ≠ pt (next i) :=
    fun h => SimplePolygonLocal.next_ne_self hn i (inj h.symm)
  obtain ⟨c,hc⟩ := exists_nonvertical pt (fun i => pt (next i)) neq
  let forward (i : Fin n) := shearX c (pt i) < shearX c (pt (next i))
  let u (i : Fin n) := if forward i then i else next i
  let v (i : Fin n) := if forward i then next i else i
  have ord (i) : shearX c (pt (u i)) < shearX c (pt (v i)) := by
    by_cases h : forward i
    · simp only [u,v,if_pos h]; exact h
    · simpa [u,v,h] using lt_of_le_of_ne (le_of_not_gt h) (hc i).symm
  have identical (i) : edgeSet (pt (u i)) (pt (v i)) = edge pt i := by
    rw [SimplePolygonLocal.edgeSet_eq_segment]
    by_cases h : forward i <;> simp [u,v,h,edge,segment_symm ℝ (pt (next i)) (pt i)]
  have even (a : Fin n) : incidence u v (fun _ => 1) a = 0 := by
    unfold incidence
    have row (i : Fin n) : (if v i = a then (1 : ZMod 2) else 0) - (if u i = a then 1 else 0) =
        (if next i = a then 1 else 0) - (if i = a then 1 else 0) := by
      by_cases h : forward i <;> simp [u,v,h,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]
    simp only [one_mul,row,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa only [← SimplePolygonLocal.rotate_eq_next] using
      (Equiv.sum_comp (finRotate n) (fun i => if i = a then (1 : ZMod 2) else 0))
  let e : Fin n := ⟨0,by omega⟩
  let p := edgePoint (pt (u e)) (pt (v e)) (1/2)
  have mid : p ∈ edge pt e := (identical e) ▸
    (show p ∈ edgeSet _ _ from ⟨1/2, ⟨by norm_num,by norm_num⟩, rfl⟩)
  have lx : shearX c (pt (u e)) < shearX c p ∧ shearX c p < shearX c (pt (v e)) := by
    dsimp [p]; rw [shear_edgePoint]; constructor <;> linarith [ord e]
  have outside (d) (hd : d ≠ e) : p ∉ edgeSet (pt (u d)) (pt (v d)) := by
    rw [identical]
    intro hit
    rcases (meet e d hd.symm p ⟨mid,hit⟩).1 with h | h <;>
      have eq := congrArg (shearX c) h <;> by_cases f : forward e <;>
      simp only [u,v,f,if_true,if_false] at lx <;> linarith [lx.1,lx.2]
  simpa only [identical] using even_separates c pt u v (fun _ => 1) ord even e one_ne_zero outside

/-- Finding one embedded circuit in the frontier suffices. -/
theorem simpleBoundary_of_cycle {A : Set Plane} (closed : IsClosed A) (reg : core A = A)
    (inside : IsPreconnected (interior A)) (outside : IsPreconnected Aᶜ)
    {n : ℕ} (hn : 3 ≤ n) (pt : Fin n → Plane) (inj : Function.Injective pt)
    (sub : (⋃ i, edge pt i) ⊆ frontier A)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ edge pt i ∩ edge pt j,
      (x = pt i ∨ x = pt (next i)) ∧ (x = pt j ∨ x = pt (next j))) :
    SimpleBoundary A :=
  ⟨n,hn,pt,inj,(minimal_separator closed reg inside outside sub (cycle_separates hn pt inj meet)).symm,meet⟩

end
end PolygonDissection.InteriorScope
#print axioms PolygonDissection.InteriorScope.simpleBoundary_of_cycle
