import PolygonDissection.TargetCornerGeometry
import PolygonDissection.CellKernelOrders

/-! Connect actual target corner data to the same subdivision witness.
No minimal polygon representation or independent corner assignment.
Draft pending target build and audit. -/
namespace PolygonDissection.CellKernelCornerBridge
open Set
open ProblemStatement CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelMarking CellKernelIntervals
open GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ}
variable (X : Set Plane) (P : A → Set Plane)
  (D : Data n v s (CommonEdgeOwners.withExterior X P))
  (V : Finset Plane)
  (hb : ∀ i, frontier (CommonEdgeOwners.withExterior X P i) =
    ⋃ k, ProblemStatement.edge (v i) k)
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (hvmem : ∀ i k, v i k ∈ V)

include hb hex hvmem in
theorem extreme_on_exterior (hX : SimplePolygon X)
    (p : Plane) (hp : p ∈ frontier X) (he : StrictExtreme X p) :
    p ∈ V ∧ onExterior D p := by
  have hc := hX.1.isClosed
  have hf := (CommonEdgeOwners.exterior_data X hc
    (SimplePolygonLocal.simple_polygon_regular_closed X hX)).2.2
  have hb' : frontier X = ⋃ k, ProblemStatement.edge (v none) k := by
    rw [← hf]
    exact hb none
  obtain ⟨k,hk⟩ := extreme_is_raw_vertex X (v none) hc hb' p hp he
  have hmem : p ∈ V := hk ▸ hvmem none k
  refine ⟨hmem,(exterior_iff_frontier D V hb hex hvmem p hmem).mpr ?_⟩
  change p ∈ frontier ((interior X)ᶜ)
  rwa [hf]

include hb hex hvmem in
/-- Every actual piece containing a target boundary point has a unique
outgoing raw dart there. This identifies actual corner ownership with
face membership, and remains true after retention. -/
theorem corner_owner_iff (hX : IsClosed X)
    (hclosed : ∀ i, IsClosed (P i)) (hcover : (⋃ i, P i) = X)
    (p : Plane) (hp : p ∈ frontier X) (hpV : p ∈ V) (i : A) :
    p ∈ P i ↔ ∃ d : Occurrence n s, D.start d=p ∧ d.1=some i := by
  have hsub : P i ⊆ X := by
    intro x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i,hx⟩
  constructor
  · intro h
    have hfront : p ∈ frontier (P i) := by
      change p ∈ closure (P i) ∧ p ∉ interior (P i)
      exact ⟨subset_closure h,fun hi => hp.2 (interior_mono hsub hi)⟩
    obtain ⟨d,ho,hd⟩ := incident_owner D V hb hex hvmem (some i) p hpV hfront
    exact ⟨d,hd,ho⟩
  · rintro ⟨d,hd,ho⟩
    have hf := cell_boundary V hb hex d (endpoint_membership D V hex d).1.1
    rw [hd,ho] at hf
    change p ∈ frontier (P i) at hf
    rw [(hclosed i).frontier_eq] at hf
    exact hf.1

/-- On a neighborhood of a uniquely owned target point the piece
equals the whole target. One lemma supplies both the short-side rays
for the acute cone and the local angle condition. -/
theorem unique_owner_germ (hclosed : ∀ i, IsClosed (P i))
    (hcover : (⋃ i, P i) = X) (p : Plane) (i : A)
    (hown : ∀ j, p ∈ P j ↔ j=i) :
    ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, x ∈ P i ↔ x ∈ X := by
  classical
  obtain ⟨U,hU,hp,h⟩ := finite_closed_localization (Finset.univ : Finset A)
    P (fun j _ => hclosed j) p
  refine ⟨U,hU,hp,fun x hx => ?_⟩
  rw [← hcover]
  constructor
  · intro hi
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro hi
    have hj : x ∈ ⋃ j ∈ (Finset.univ : Finset A), P j := by simpa using hi
    obtain ⟨j,_,hj,hxj⟩ := (h x hx).mp hj
    have hj' := (hown j).mp hj
    rwa [hj'] at hxj

end
end PolygonDissection.CellKernelCornerBridge
