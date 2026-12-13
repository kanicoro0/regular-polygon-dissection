import PolygonDissection.Research.RowGraph.AngularConnectivity
import PolygonDissection.Research.RowGraph.OrientedCells

/-! # Euler surplus by counting the same turns by vertex and by face -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellAngularFiber
open LeafAngleSupply LeafIncidentRays DirectedAngle Aligned
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  (D : Data n v s Q) (V : Finset Plane)
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)
  (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))

open CellKernelCount LeafRawPlacement CommonEdgeOwners

include hn hv hb hs hex mem hd in
/-- Each vertex accounts for one half-turn per incidence, less one
full turn. Flat sectors and subdivisions cancel automatically. -/
theorem vertex_sum (range : Set.range D.start = (↑V : Set Plane)) :
    ∑ i, curvatureSum D i = (∑ p : ↥V, (degree D p.val - 2) : ℕ) * π := by
  have maps : ∀ d ∈ Finset.univ, D.start d ∈ V := fun d _ =>
    show D.start d ∈ (V : Set Plane) by rw [← range]; exact Set.mem_range_self d
  have expand : ∑ i, curvatureSum D i = ∑ d, (π - rawAngle D d) :=
    (Fintype.sum_sigma (fun d : Occurrence n s => π - rawAngle D d)).symm
  rw [expand,← Finset.sum_fiberwise_of_maps_to maps,← Finset.sum_subtype V (p := (· ∈ V))
    (fun _ => Iff.rfl) (fun p => degree D p - 2), Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have m : p ∈ Set.range D.start := by rw [range]; exact hp
  obtain ⟨a,ha⟩ := m
  letI : Nonempty (Fiber D p) := ⟨⟨a,ha⟩⟩
  have l := angle_sum D V hn hv hb hs hex mem hd p
  have e : degree D p = Fintype.card (Fiber D p) := by
    rw [degree_eq_card,Nat.card_eq_fintype_card]
  rw [Finset.sum_subtype _ (p := fun d => D.start d = p) (by simp),
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_sub (degree_ge_two D p a ha),e,Nat.cast_ofNat]
  change _ - ∑ d : Fiber D p, sectorAngle D p d = _
  rw [l,sub_mul]

/-- Put the closed exterior back in the finite cover, using only
closedness and regularity. No polygon hypothesis is needed here. -/
theorem exterior_cover {I : Type*} (H : Set Plane) (P : I → Set Plane)
    (cl : IsClosed H) (reg : closure (interior H) = H)
    (c : ∀ i, IsClosed (P i)) (r : ∀ i, closure (interior (P i)) = P i)
    (cov : (⋃ i, P i) = H) (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    (∀ i, IsClosed (withExterior H P i)) ∧
    (∀ i, closure (interior (withExterior H P i)) = withExterior H P i) ∧
    (⋃ i, withExterior H P i) = Set.univ ∧
    Pairwise (fun i j => Disjoint (interior (withExterior H P i)) (interior (withExterior H P j))) := by
  have e := exterior_data H cl reg
  have d (i) : Disjoint (interior (withExterior H P none)) (interior (P i)) := by
    change Disjoint (interior (interior H)ᶜ) _
    rw [e.1]
    exact disjoint_compl_left.mono_right (interior_subset.trans (cov ▸ Set.subset_iUnion P i))
  refine ⟨fun i => Option.rec isOpen_interior.isClosed_compl c i,
    fun i => Option.rec e.2.1 r i,Set.eq_univ_of_forall fun x => ?_,?_⟩
  · apply Set.mem_iUnion.mpr
    by_cases h : x ∈ H
    · obtain ⟨j,m⟩ := Set.mem_iUnion.mp (cov ▸ h)
      exact ⟨some j,m⟩
    exact ⟨none,fun t => h (interior_subset t)⟩
  rintro (_|i) (_|j) ne
  · exact (ne rfl).elim
  · exact d j
  · exact (d i).symm
  exact dis (fun t => ne (congrArg some t))

theorem outside_frontier {I : Type*} {H : Set Plane} {P : I → Set Plane} (s : SimplePolygon H) :
    frontier (withExterior H P none) = frontier H :=
  (exterior_data H s.1.isClosed (simple_regular _ s)).2.2

variable {K : Type*} [Fintype K]

/-- The angle proof of Euler for a finite exact cover of a Jordan
polygon. It uses no connectivity premise on the graph of cells. -/
theorem dissection (H : Set Plane) (P : K → Set Plane) (hH : SimplePolygon H)
    (hp : ∀ i, SimplePolygon (P i)) (cov : (⋃ i, P i) = H)
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    ∃ w : Raw (withExterior H P),
      (∑ p : ↥w.vertices, (degree w.data p.val - 2)) + 2 = 2 * Fintype.card K := by
  have boundary (i : Option K) : SimpleBoundary (withExterior H P i) := by
    cases i with
    | some j => exact (hp j).2.2
    | none =>
      obtain ⟨n,hn,v,hv,hb,hs⟩ := hH.2.2
      exact ⟨n,hn,v,hv,(outside_frontier hH).trans hb,hs⟩
  choose n hn v hv hb hs using boundary
  obtain ⟨s,hex⟩ := all_exact_subdivisions n v hn hv
  let V := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have mem (i) (j) : v i j ∈ V :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  obtain ⟨hc,hr,cover,hd⟩ := exterior_cover H P hH.1.isClosed
    (simple_regular _ hH) (fun i => (hp i).1.isClosed) (fun i => simple_regular _ (hp i)) cov dis
  obtain ⟨D⟩ := cells hn hv hb hs hex mem hc hr hd cover
  have range := start_range_eq D hb hex
  have rot := rotation D V hn hv hb hs hex mem hd
  have total := vertex_sum D V hn hv hb hs hex mem hd range
  obtain ⟨out,reach⟩ := outside_connected D V hn hv hb hs hex mem hd none (by
    rintro (_|j) ne
    · exact (ne rfl).elim
    exact (hp j).1)
  have face (j : K) : curvatureSum D (some j) = 2 * π :=
    bounded D V hn hv hb hs hex mem _ (hp j).1
  have u : (∑ p : ↥V, (degree D p.val - 2)) + 2 = 2 * Fintype.card K := by
    rw [Fintype.sum_option,out] at total
    simp_rw [face] at total
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
    have e : (((∑ p : ↥V, (degree D p.val - 2) : ℕ) : ℝ) + 2) = 2 * (Fintype.card K : ℝ) := by
      apply mul_right_cancel₀ Real.pi_pos.ne'
      linarith only [total]
    exact_mod_cast e
  have count (h : Fintype.card K = 3) := kernel_count D V range h u
  exact ⟨⟨n,v,s,D,V,hn,hv,hb,hs,hex,mem,range,rot,count,reach⟩,u⟩

end
end PolygonDissection.Research.RowGraph.Secant
