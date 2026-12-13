import PolygonDissection.Research.RowGraph.Incidence
import PolygonDissection.Research.RowGraph.PolygonDomains

/-! # Two owners off the vertices, without a common chart for all the faces -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open CellOrientation Set DirectedCells CellIncidence CellEdgeGraph CellAngularFiber CellAngleArc CellAngularCircle
open LeafAngleSupply LeafIncidentRays DirectedAngle Aligned
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  {V : Finset Plane}
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)
  (hc : ∀ i, IsClosed (Q i)) (hr : ∀ i, closure (interior (Q i)) = Q i)
  (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))

include hn hv hb hs hc hr

theorem straight_germ (i : I) (x : Plane) (miss : ∀ k, x ≠ v i k) (m : x ∈ frontier (Q i)) :
    ∃ u : ℂ, u ≠ 0 ∧ LeftGerm (Q i) x u := by
  obtain ⟨k,h⟩ := mem_iUnion.mp ((hb i) ▸ m : x ∈ ⋃ k, ProblemStatement.edge (v i) k)
  rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] at h
  have e := on_line h
  obtain ⟨t,lt,rfl⟩ := h
  have a : 0 < t := lt.1.lt_of_ne (fun s => miss k (by simp [← s,edgePoint]))
  have b : t < 1 := lt.2.lt_of_ne (fun s => miss (ProblemStatement.next k) (by simp [s,edgePoint]))
  obtain ⟨_,w⟩ := orientation _ _ (hn i) (hv i) (hb i) (hs i) (hc i) (hr i)
  exact germ (w k t a b) e ((hv i).ne (SimplePolygonLocal.next_ne_self (hn i) k).symm)

include hd mem

/-- The index set need not be finite and the polygons need not cover. -/
theorem at_most_two (x : Plane) (miss : x ∉ V) (i j k : I) (e : i ≠ j)
    (a : x ∈ Q i) (b : x ∈ Q j) (c : x ∈ Q k) : k = i ∨ k = j := by
  by_contra! ne
  have g (l : I) := straight_germ hn hv hb hs hc hr l x (fun u h => miss (h.symm ▸ mem l u))
  obtain ⟨_,u,p⟩ := g i (overlap_boundary hc hr hd e a b)
  obtain ⟨_,v,q⟩ := g j (overlap_boundary hc hr hd e.symm b a)
  obtain ⟨_,w,r⟩ := g k (overlap_boundary hc hr hd ne.1 c a)
  exact no_three p q r u v w (hd e) (hd ne.1.symm) (hd ne.2.symm)

variable [Finite I] (cover : (⋃ i, Q i) = univ)
include cover

theorem coowner (i) (x : Plane) (miss : x ∉ V) (a : x ∈ frontier (Q i)) :
    ∃ j, i ≠ j ∧ ∀ l, x ∈ frontier (Q l) ↔ l = i ∨ l = j := by
  let S := ⋃ j : {j // j ≠ i}, Q j.val
  have closed : IsClosed S := isClosed_iUnion_of_finite fun j => hc _
  have sub : (Q i)ᶜ ⊆ S := by
    intro y hy
    obtain ⟨j,m⟩ := mem_iUnion.mp (show y ∈ ⋃ j, Q j by rw [cover]; trivial)
    exact mem_iUnion.mpr ⟨⟨j,fun e => hy (e ▸ m)⟩,m⟩
  obtain ⟨⟨j,e⟩,b⟩ := mem_iUnion.mp (show x ∈ S from closure_minimal sub closed
    ((show x ∈ closure (Q i) ∩ closure (Q i)ᶜ by rwa [← frontier_eq_closure_inter_closure]).2))
  have h := (hc i).frontier_subset a
  refine ⟨j,e.symm,fun l => ⟨fun m => at_most_two hn hv hb hs mem hc hr hd x miss
    i j l e.symm h b ((hc l).frontier_subset m),?_⟩⟩
  rintro (rfl|rfl)
  · exact a
  exact overlap_boundary hc hr hd e b h

theorem owners (i) (x : Plane) (miss : x ∉ V) (a : x ∈ frontier (Q i)) :
    ∃ j k, j ≠ k ∧ ∀ l, x ∈ frontier (Q l) ↔ l = j ∨ l = k :=
  ⟨i,coowner hn hv hb hs mem hc hr hd cover i x miss a⟩

include hex in
/-- Subdivide at all vertices of all polygons. A finite closed cover
argument propagates the unique opposite face along the open cell. -/
theorem twins : ∃ t : Occurrence n s → Occurrence n s, Function.Involutive t ∧
    ∀ d, t d ≠ d ∧ occurrenceSet v s (t d) = occurrenceSet v s d ∧ (t d).1 ≠ d.1 := by
  have top (d : Occurrence n s) := cell_topology V _ _ _ (hex d.1 d.2.1) d.2.2
  refine Incidence.twins (V : Set Plane) (occurrenceSet v s) Sigma.fst (locallyFinite_of_finite _)
    (fun d => (top d).2.1) (fun d => (top d).2.2.1) (fun d => (top d).2.2.2) ?_
  rintro d x ⟨m,miss⟩
  obtain ⟨j,dj,c⟩ := coowner hn hv hb hs mem hc hr hd cover d.1 x miss (cell_boundary V hb hex d m)
  obtain ⟨e,ej,u⟩ := LocalRotationCover.boundary_cell_cover Q n v s V hb hex mem j x
    ((c j).mpr (.inr rfl))
  refine ⟨e,fun h => dj (h.symm.trans ej),u,fun k v => ?_⟩
  exact ((c _).mp (cell_boundary V hb hex k v)).imp
    (fun r => same_owner_eq V hn hv hs hex mem k d r x miss v m)
    (fun r => same_owner_eq V hn hv hs hex mem k e (r.trans ej.symm) x miss v u)

end
end PolygonDissection.Research.RowGraph.Secant
