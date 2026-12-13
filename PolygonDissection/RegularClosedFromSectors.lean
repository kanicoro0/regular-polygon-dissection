import PolygonDissection.LocalSectors

open Set
namespace PolygonDissection.RegularClosedFromSectors

/-- A preconnected region avoiding a closed set's boundary lies entirely inside
or entirely outside. -/
theorem side_dichotomy {X : Type*} [TopologicalSpace X] (P S : Set X)
    (hP : IsClosed P) (hS : IsPreconnected S) (havoid : Disjoint S (frontier P)) :
    S ⊆ interior P ∨ S ⊆ Pᶜ := by
  apply hS.subset_or_subset isOpen_interior hP.isOpen_compl
    (Set.disjoint_left.mpr (fun x hx hn => hn (interior_subset hx)))
  intro x hx
  by_cases hp : x ∈ P
  · left
    by_contra hn
    exact Set.disjoint_left.mp havoid hx (by rw [hP.frontier_eq]; exact ⟨hp, hn⟩)
  · exact Or.inr hp

/-- The topology supplied by two sectors makes the trace of closure(interior P)
open in the boundary. Sector construction is a separate geometric obligation. -/
theorem trace_open_of_local_sides {X : Type*} [TopologicalSpace X]
    (P : Set X) (hP : IsClosed P)
    (hlocal : ∀ p ∈ frontier P, ∃ U A B : Set X,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B) :
    IsOpen {p : frontier P | (p : X) ∈ closure (interior P)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨U,A,B,hU,hpU,hA,hB,hsides,hclA,hclB⟩ := hlocal p p.property
  have hsubA : A ⊆ U \ frontier P := by rw [hsides]; exact subset_union_left
  have hsubB : B ⊆ U \ frontier P := by rw [hsides]; exact subset_union_right
  have hdisA : Disjoint A (frontier P) :=
    Set.disjoint_left.mpr (fun x hx hf => (hsubA hx).2 hf)
  have hdisB : Disjoint B (frontier P) :=
    Set.disjoint_left.mpr (fun x hx hf => (hsubB hx).2 hf)
  obtain ⟨x,hxU,hxI⟩ := mem_closure_iff.mp hp U hU hpU
  have hxF : x ∉ frontier P := by
    rw [hP.frontier_eq]
    exact fun h => h.2 hxI
  have hxside : x ∈ A ∪ B := by rw [← hsides]; exact ⟨hxU,hxF⟩
  have hprop : U ∩ frontier P ⊆ closure (interior P) := by
    rcases hxside with hxA | hxB
    · rcases side_dichotomy P A hP hA hdisA with hi | ho
      · exact hclA.trans (closure_mono hi)
      · exact False.elim (ho hxA (interior_subset hxI))
    · rcases side_dichotomy P B hP hB hdisB with hi | ho
      · exact hclB.trans (closure_mono hi)
      · exact False.elim (ho hxB (interior_subset hxI))
  have hopen : IsOpen ((Subtype.val : frontier P → X) ⁻¹' U) :=
    hU.preimage continuous_subtype_val
  exact Filter.mem_of_superset (hopen.mem_nhds hpU)
    (fun q hq => hprop ⟨hq,q.property⟩)

/-- Connected boundary propagates local interior adherence to every boundary
point. No connectedness of interior P or of the exterior is needed. -/
theorem regular_closed_of_trace_open {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (P : Set X) (hP : IsClosed P)
    (hne : (interior P).Nonempty) (hproper : interior P ≠ univ)
    (hconn : IsPreconnected (frontier P))
    (hopen : IsOpen {p : frontier P | (p : X) ∈ closure (interior P)}) :
    closure (interior P) = P := by
  letI : PreconnectedSpace (frontier P) := isPreconnected_iff_preconnectedSpace.mp hconn
  let C : Set (frontier P) := {p | (p : X) ∈ closure (interior P)}
  have hclosed : IsClosed C := isClosed_closure.preimage continuous_subtype_val
  have hcnonempty : C.Nonempty := by
    obtain ⟨x,hx⟩ := nonempty_frontier_iff.mpr ⟨hne,hproper⟩
    have hxcl : x ∈ closure (interior P) := hx.1
    have hxP : x ∈ P := closure_minimal interior_subset hP hxcl
    have hxnot : x ∉ interior P := by simpa only [interior_interior] using hx.2
    exact ⟨⟨x, by rw [hP.frontier_eq]; exact ⟨hxP,hxnot⟩⟩, hxcl⟩
  have hCall : C = univ := by
    rcases isClopen_iff.mp (show IsClopen C from ⟨hclosed,hopen⟩) with h | h
    · exact False.elim (hcnonempty.ne_empty h)
    · exact h
  apply Set.Subset.antisymm (closure_minimal interior_subset hP)
  intro x hx
  by_cases hi : x ∈ interior P
  · exact subset_closure hi
  · have hxf : x ∈ frontier P := by rw [hP.frontier_eq]; exact ⟨hx,hi⟩
    have : (⟨x,hxf⟩ : frontier P) ∈ C := by rw [hCall]; trivial
    exact this

theorem regular_closed_of_local_sides {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (P : Set X) (hP : IsClosed P)
    (hne : (interior P).Nonempty) (hproper : interior P ≠ univ)
    (hconn : IsPreconnected (frontier P))
    (hlocal : ∀ p ∈ frontier P, ∃ U A B : Set X,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B) :
    closure (interior P) = P :=
  regular_closed_of_trace_open P hP hne hproper hconn
    (trace_open_of_local_sides P hP hlocal)

/-- Once the local-sector construction is supplied, interior disjointness
forces even the boundary of the first part to avoid the other interior. -/
theorem local_sides_prevent_boundary_intrusion {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (P Q : Set X) (hP : IsClosed P)
    (hne : (interior P).Nonempty) (hproper : interior P ≠ univ)
    (hconn : IsPreconnected (frontier P))
    (hlocal : ∀ p ∈ frontier P, ∃ U A B : Set X,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B)
    (hdisjoint : Disjoint (interior P) (interior Q)) :
    Disjoint P (interior Q) := by
  rw [← regular_closed_of_local_sides P hP hne hproper hconn hlocal]
  exact hdisjoint.closure_left isOpen_interior

end PolygonDissection.RegularClosedFromSectors

#print axioms PolygonDissection.RegularClosedFromSectors.side_dichotomy

#print axioms PolygonDissection.RegularClosedFromSectors.trace_open_of_local_sides

#print axioms PolygonDissection.RegularClosedFromSectors.regular_closed_of_trace_open

#print axioms PolygonDissection.RegularClosedFromSectors.regular_closed_of_local_sides

#print axioms PolygonDissection.RegularClosedFromSectors.local_sides_prevent_boundary_intrusion
