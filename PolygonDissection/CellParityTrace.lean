import PolygonDissection.CellEdgeGraph
import PolygonDissection.BoundaryParityTrace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Field.ZMod

open Set
namespace PolygonDissection.CellParityTrace
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness DirectedCells CellIncidence CellEdgeGraph RayParityPlane
noncomputable section

variable {I : Type*} [Finite I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : DecidableEq I := Classical.decEq I

local instance (D : Data n v s Q) (c : ℝ) : Fintype (Edge D c) := Fintype.ofFinite _

variable (D : Data n v s Q) (c : ℝ) (V : Finset Plane)
  (hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V)

def rayValue (w : Edge D c → ZMod 2) : Plane → ZMod 2 :=
  planeValue c (fun p : ↥V => p.val) (source D c V hends) (target D c V hends) w

theorem interior_off_cells
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (i : I) (p : Plane) (hp : p ∈ interior (Q i)) (d : Occurrence n s) :
    p ∉ edgeSet (D.start d) (D.finish d) := by
  rw [← occurrence_support]
  intro hd
  have hf := cell_boundary V hb hex d hd
  by_cases he : i = d.1
  · rw [← he,(hc i).frontier_eq] at hf
    exact hf.2 hp
  · have hj : p ∈ Q d.1 := by rw [(hc d.1).frontier_eq] at hf; exact hf.1
    have h := overlap_boundary hc hreg hdis he (interior_subset hp) hj
    rw [(hc i).frontier_eq] at h
    exact h.2 hp

theorem interior_value_eq
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (w : Edge D c → ZMod 2)
    (heven : ∀ a, RayParityAlgebra.incidence (source D c V hends) (target D c V hends) w a = 0)
    (i : I) (S : Set Plane) (hS : S ⊆ interior (Q i)) (hpre : IsPreconnected S)
    (x : Plane) (hx : x ∈ S) (y : Plane) (hy : y ∈ S) :
    rayValue D c V hends w x = rayValue D c V hends w y := by
  classical
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hpre
  have hf : IsLocallyConstant (fun z : S => rayValue D c V hends w z.val) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    obtain ⟨U,hU,hzU,heq⟩ := plane_value_locally_constant c (fun a : ↥V => a.val)
      (source D c V hends) (target D c V hends) w (fun e => e.property) heven z.val
      (fun e => interior_off_cells D V hb hex hc hreg hdis i z.val (hS z.property) e.val)
    exact ⟨Subtype.val ⁻¹' U,hU.preimage continuous_subtype_val,hzU,
      fun a ha => heq a.val ha⟩
  exact hf.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

/-- Every face, including the exterior, gets one boundary trace value.
The inputs are exactly the raw simple-boundary and regular-closed facts
already derived from the original dissection. Interior connectedness is
not assumed or needed. -/
theorem boundary_traces
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hbound : ∀ i, ProblemStatement.SimpleBoundary (Q i))
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (w : Edge D c → ZMod 2)
    (heven : ∀ a, RayParityAlgebra.incidence (source D c V hends) (target D c V hends) w a = 0) :
    ∃ l : I → ZMod 2, ∀ i p, p ∈ frontier (Q i) → ∃ U : Set Plane,
      IsOpen U ∧ p ∈ U ∧ ∀ z ∈ U ∩ interior (Q i), rayValue D c V hends w z = l i := by
  have hne (i : I) : (frontier (Q i)).Nonempty := by
    obtain ⟨k,hk,u,_,hu,_⟩ := hbound i
    have hk0 : 0 < k := by omega
    let a : Fin k := ⟨0,hk0⟩
    refine ⟨u a,?_⟩
    rw [hu]
    exact mem_iUnion.mpr ⟨a,by
      rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
      exact ⟨0,⟨le_refl _,zero_le_one⟩,by simp [edgePoint]⟩⟩
  have one (i : I) := BoundaryParityTrace.constant_boundary_trace (Q i)
    (rayValue D c V hends w) (hc i) (hreg i)
    (SimplePolygonLocal.simple_boundary_preconnected _ (hbound i)) (hne i)
    (fun p hp => by
      obtain ⟨U,A,B,hU,hpU,hA,hB,hs,_,_⟩ :=
        SimplePolygonLocal.simple_boundary_local_sides _ (hbound i) p hp
      exact ⟨U,A,B,hU,hpU,hA,hB,hs⟩)
    (interior_value_eq D c V hends hb hex hc hreg hdis w heven i)
  choose l hl using one
  exact ⟨l,hl⟩

theorem signedLine_transverse_midpoint (a b : Plane) (c t : ℝ) :
    CellOrientation.signedLine a b (transverse c (edgePoint a b (1/2)) t) =
      (shearX c b - shearX c a)*t := by
  simp only [CellOrientation.signedLine,transverse,edgePoint,shearX,det]
  ring

/-- The checked interior germs identify the two transverse samples with
the two actual owners, so the geometric ray jump is their trace difference. -/
theorem trace_difference
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (w : Edge D c → ZMod 2) (l : I → ZMod 2)
    (htrace : ∀ i p, p ∈ frontier (Q i) → ∃ U : Set Plane,
      IsOpen U ∧ p ∈ U ∧ ∀ z ∈ U ∩ interior (Q i), rayValue D c V hends w z = l i)
    (hoff : ∀ e f : Edge D c, f ≠ e →
      edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
        edgeSet (D.start f.val) (D.finish f.val)) (e : Edge D c) :
    w e = l (D.twin e.val).1 - l e.val.1 := by
  classical
  let p := edgePoint (D.start e.val) (D.finish e.val) (1/2)
  have hp : p ∈ occurrenceSet v s e.val := by
    rw [occurrence_support]
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  have hpt : p ∈ occurrenceSet v s (D.twin e.val) := (D.twin_cell e.val).symm ▸ hp
  obtain ⟨U,hU,hpU,hu⟩ := htrace e.val.1 p (cell_boundary V hb hex e.val hp)
  obtain ⟨T,hT,hpT,ht⟩ := htrace (D.twin e.val).1 p
    (cell_boundary V hb hex (D.twin e.val) hpt)
  have hg := D.left_germ e.val.1 e.val.2
  change CellOrientation.SideAt (Q e.val.1) (D.start e.val) (D.finish e.val) p true at hg
  obtain ⟨G,hG,hpG,hg⟩ := hg
  have hgt := D.left_germ (D.twin e.val).1 (D.twin e.val).2
  have hmid : edgePoint (D.start (D.twin e.val)) (D.finish (D.twin e.val)) (1/2) = p := by
    rw [twin_start,twin_finish]
    ext <;> simp only [p,edgePoint] <;> ring
  change CellOrientation.SideAt (Q (D.twin e.val).1)
    (D.start (D.twin e.val)) (D.finish (D.twin e.val))
    (edgePoint (D.start (D.twin e.val)) (D.finish (D.twin e.val)) (1/2)) true at hgt
  rw [hmid] at hgt
  obtain ⟨H,hH,hpH,hgt⟩ := hgt
  let N := (U ∩ T) ∩ (G ∩ H)
  obtain ⟨t,ht0,hminus,hplus,hcross⟩ := midpoint_cross c (fun a : ↥V => a.val)
    (source D c V hends) (target D c V hends) w (fun f => f.property) e p rfl
    (hoff e) N ((hU.inter hT).inter (hG.inter hH)) ⟨⟨hpU,hpT⟩,hpG,hpH⟩
  have hplusI : transverse c p t ∈ interior (Q e.val.1) := by
    apply (hg _ hplus.2.1).mpr
    change 0 < CellOrientation.signedLine _ _ _
    rw [signedLine_transverse_midpoint]
    exact mul_pos (sub_pos.mpr e.property) ht0
  have hminusI : transverse c p (-t) ∈ interior (Q (D.twin e.val).1) := by
    apply (hgt _ hminus.2.2).mpr
    change 0 < CellOrientation.signedLine _ _ _
    rw [twin_start,twin_finish,CellOrientation.signedLine_reverse,
      signedLine_transverse_midpoint]
    nlinarith [mul_pos (sub_pos.mpr e.property) ht0]
  have hm := ht _ ⟨hminus.1.2,hminusI⟩
  have hp' := hu _ ⟨hplus.1.1,hplusI⟩
  change rayValue D c V hends w (transverse c p (-t)) -
    rayValue D c V hends w (transverse c p t) = w e at hcross
  rw [hm,hp'] at hcross
  exact hcross.symm

/-- Every even weight on the actual cells is a difference of face labels.
This is the geometric surjectivity direction of the cycle-space theorem. -/
theorem kernel_in_potential_range
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hbound : ∀ i, ProblemStatement.SimpleBoundary (Q i))
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hoff : ∀ e f : Edge D c, f ≠ e →
      edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
        edgeSet (D.start f.val) (D.finish f.val)) (r : ↥V) (i₀ : I) :
    LinearMap.ker (ReducedIncidence.boundary (K := ZMod 2) r
      (source D c V hends) (target D c V hends)) ≤
    LinearMap.range (ReducedIncidence.potential (K := ZMod 2) i₀
      (fun e : Edge D c => e.val.1) (fun e => (D.twin e.val).1)) := by
  classical
  intro w hw
  have heven : ∀ a, RayParityAlgebra.incidence (source D c V hends)
      (target D c V hends) w a = 0 := by
    have hother (a : ↥V) (ha : a ≠ r) : RayParityAlgebra.incidence
        (source D c V hends) (target D c V hends) w a = 0 := by
      have h := congrFun (LinearMap.mem_ker.mp hw) ⟨a,ha⟩
      simpa only [ReducedIncidence.boundary_apply,RayParityAlgebra.incidence,Pi.zero_apply] using h
    intro a
    by_cases ha : a = r
    · subst a
      exact RayParityAlgebra.incidence_root_zero _ _ w r hother
    · exact hother a ha
  obtain ⟨l,hl⟩ := boundary_traces D c V hends hb hex hbound hc hreg hdis w heven
  let x : {i : I // i ≠ i₀} → ZMod 2 := fun i => l i.val - l i₀
  have hext (i : I) : ReducedIncidence.extendZero i₀ x i = l i - l i₀ := by
    by_cases h : i = i₀
    · subst i
      simp [ReducedIncidence.extendZero]
    · simp [ReducedIncidence.extendZero,h,x]
  refine ⟨x,?_⟩
  funext e
  change ReducedIncidence.extendZero i₀ x (D.twin e.val).1 -
    ReducedIncidence.extendZero i₀ x e.val.1 = w e
  rw [hext,hext,trace_difference D c V hends hb hex w l hl hoff e]
  ring

end
end PolygonDissection.CellParityTrace
