import PolygonDissection.Research.RowGraph.WholeRow
import PolygonDissection.Research.RowGraph.JointBudget
import PolygonDissection.Research.RowGraph.Motion
import PolygonDissection.Research.RowGraph.SideChain

/-! # A regular orbit inside the host from a full fan of equal angles and lengths -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open LeafTreeSupport LeafRealAngleFiber CornerDeletion Aligned Tiling
open scoped Real
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
theorem slot_start (i : Piece D.t) : D.slotLength (.inl i,false) =
    Real.sqrt (sqDist (D.t.edges.p i.val) (D.t.edges.q i.val)) := rfl

variable {x : D.V} (s : D.side x = false)
include s

theorem regular_fan {t L : ℝ}
    (full : angleSum D.source D.target D.angle x = 2)
    (ang : ∀ e, incident D.source D.target x e → D.angle e = t)
    (len : ∀ d, D.vertex d = x → D.slotLength d = L) :
    ∃ u : ℂ, ‖u‖ = L ∧ ∀ n : ℕ, ∃ y ∈ H, vector (D.point x) y = rot (t*π)^n * u := by
  let p := D.point x
  let A := D.t.data
  let v (i : Fiber A p) := dir (ray A i.val)
  have active := D.active₁ x s
  have bound := D.left.omitted_bound D.t (active_vertex D.t active)
  rw [D.mass₁ _ s] at full
  have kept (i : Fiber A p) : i ∈ trueSectors A p := by
    by_contra n
    have low : 1 ≤ (omitted D.t p).card := Finset.card_pos.mpr ⟨i,Finset.mem_compl.mpr n⟩
    have k : (1:ℝ) ≤ (omitted D.t (D.point x)).card := by exact_mod_cast low
    linarith
  have turn (i : Fiber A p) : v (ccw A p i) = rot (t*π) * v i := by
    obtain ⟨c,hc,e⟩ := raw_covers_kept A D.t.cornerEquivalence D.t.corner_coordinates
      p i ((mem_trueSectors A p i).mp (kept i))
    obtain ⟨j,rfl⟩ := D.leftCorner.surjective c
    have h := ang j ((D.source_iff _ s j).mpr hc)
    rw [angle,e,angle_on_fiber,div_eq_iff Real.pi_ne_zero] at h
    rw [← h]
    exact (dir_turn _ _).symm
  have arm (i : Fiber A p) : ∃ y ∈ H, vector p y = (L:ℂ) * v i := by
    obtain ⟨ne,k⟩ := (sector_mem D.t i).mp (kept i)
    let c : Corner A := ⟨i.val,k⟩
    let a : Piece D.t := realEdge D.t (x := c) ne
    have here : D.vertex (.inl a,false) = x := D.ext_vertex s.symm i.property
    have size : ‖vector (D.t.edges.p c) (D.t.edges.q c)‖ = L := by
      rw [vector_size]
      exact (D.slot_start a).symm.trans (len (.inl a,false) here)
    obtain ⟨j,own⟩ := a.property
    refine ⟨D.t.edges.q c,D.left.piece_subset j
      (D.left.step_inside D.t (j := c) own (right_mem_segment ..)),?_⟩
    have f := norm_dir_mul (vector (D.t.edges.p c) (D.t.edges.q c))
    rw [size,dir,first_ray D.t c] at f
    exact (congrArg (fun z => vector z (D.t.edges.q c)) (show p = D.t.edges.p c from
      i.property.symm)).trans f.symm
  obtain ⟨i,_⟩ := active
  refine ⟨(L:ℂ)*v i,?_,?_⟩
  · have pos : 0 ≤ L := by
      obtain ⟨d,hd⟩ := x.property
      exact (Real.sqrt_nonneg _).trans_eq (len d (Subtype.ext hd))
    simp [norm_mul,v,abs_of_nonneg pos]
  intro n
  have a : v ((ccw A p)^[n] i) = rot (t*π)^n * v i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',turn,ih,pow_succ',mul_assoc]
  obtain ⟨y,m,h⟩ := arm ((ccw A p)^[n] i)
  exact ⟨y,m,h.trans (by rw [a];ring)⟩

end Diagram

end
end PolygonDissection.Research.RowGraph
