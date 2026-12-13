import PolygonDissection.CellOrientation
import PolygonDissection.FiniteClosedCover

open Set
namespace PolygonDissection.BoundaryParityTrace
open RegularClosedFromSectors

/-- The weak two-side interface already supplies a preconnected local
interior at every boundary point of a closed regular region. No global
connectedness of its interior is needed. -/
theorem local_interior_preconnected {X : Type*} [TopologicalSpace X]
    (P U A B : Set X) (hP : IsClosed P)
    (hreg : closure (interior P) = P)
    {p : X} (hp : p ∈ frontier P) (hU : IsOpen U) (hpU : p ∈ U)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hsides : U \ frontier P = A ∪ B) :
    IsPreconnected (U ∩ interior P) ∧ (U ∩ interior P).Nonempty := by
  have hpP : p ∈ P := by
    rw [hP.frontier_eq] at hp
    exact hp.1
  have hpcl : p ∈ closure (interior P) := by rw [hreg]; exact hpP
  obtain ⟨x,hxU,hxI⟩ := mem_closure_iff.mp hpcl U hU hpU
  have hsubA : A ⊆ U \ frontier P := by rw [hsides]; exact subset_union_left
  have hsubB : B ⊆ U \ frontier P := by rw [hsides]; exact subset_union_right
  have hside (y : X) (hy : y ∈ U ∩ interior P) : y ∈ A ∪ B := by
    rw [← hsides]
    exact ⟨hy.1,fun hf => by rw [hP.frontier_eq] at hf; exact hf.2 hy.2⟩
  refine ⟨?_,⟨x,hxU,hxI⟩⟩
  rcases CellOrientation.two_side_choice P U A B p hP hreg hU hpU hp hA hB hsides with
    ⟨ha,hb⟩ | ⟨hb,ha⟩
  · have he : U ∩ interior P = A := by
      ext y
      constructor
      · intro hy
        rcases hside y hy with h | h
        · exact h
        · exact False.elim (hb h (interior_subset hy.2))
      · intro hy
        exact ⟨(hsubA hy).1,ha hy⟩
    rw [he]
    exact hA
  · have he : U ∩ interior P = B := by
      ext y
      constructor
      · intro hy
        rcases hside y hy with h | h
        · exact False.elim (ha h (interior_subset hy.2))
        · exact h
      · intro hy
        exact ⟨(hsubB hy).1,hb hy⟩
    rw [he]
    exact hB

/-- A finite-valued function constant on preconnected subsets of a
region's interior has one boundary trace value. The output gives open
neighborhoods on the original space, rather than a new boundary function.
This is the interface needed for the ray-parity bit. -/
theorem constant_boundary_trace {X L : Type*} [TopologicalSpace X] [Finite L]
    (P : Set X) (f : X → L) (hP : IsClosed P)
    (hreg : closure (interior P) = P)
    (hconn : IsPreconnected (frontier P)) (hne : (frontier P).Nonempty)
    (hlocal : ∀ p ∈ frontier P, ∃ U A B : Set X,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B)
    (hf : ∀ S : Set X, S ⊆ interior P → IsPreconnected S →
      ∀ x ∈ S, ∀ y ∈ S, f x = f y) :
    ∃ l : L, ∀ p ∈ frontier P, ∃ U : Set X,
      IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U ∩ interior P, f x = l := by
  let E : L → Set X := fun l => closure {x | x ∈ interior P ∧ f x = l}
  have localValue (p : X) (hp : p ∈ frontier P) :
      ∃ U : Set X, ∃ l : L, IsOpen U ∧ p ∈ U ∧
        ∀ x ∈ U ∩ interior P, f x = l := by
    obtain ⟨U,A,B,hU,hpU,hA,hB,hs⟩ := hlocal p hp
    obtain ⟨hpre,x,hx⟩ :=
      local_interior_preconnected P U A B hP hreg hp hU hpU hA hB hs
    exact ⟨U,f x,hU,hpU,fun y hy => hf _ inter_subset_right hpre y hy x hx⟩
  have localClosure (p : X) (hp : p ∈ frontier P) (U : Set X) (l : L)
      (hU : IsOpen U) (hpU : p ∈ U)
      (hl : ∀ x ∈ U ∩ interior P, f x = l) (k : L) :
      p ∈ E k ↔ k = l := by
    constructor
    · intro hk
      obtain ⟨x,hxU,hx⟩ := mem_closure_iff.mp hk U hU hpU
      exact hx.2.symm.trans (hl x ⟨hxU,hx.1⟩)
    · rintro rfl
      apply mem_closure_iff.mpr
      intro V hV hpV
      have hpP : p ∈ P := by rw [hP.frontier_eq] at hp; exact hp.1
      have hpcl : p ∈ closure (interior P) := by rw [hreg]; exact hpP
      obtain ⟨x,hx,hxI⟩ := mem_closure_iff.mp hpcl (V ∩ U) (hV.inter hU) ⟨hpV,hpU⟩
      exact ⟨x,hx.1,hxI,hl x ⟨hx.2,hxI⟩⟩
  have hcover : frontier P ⊆ ⋃ l, E l := by
    intro p hp
    obtain ⟨U,l,hU,hpU,hl⟩ := localValue p hp
    exact mem_iUnion.mpr ⟨l,(localClosure p hp U l hU hpU hl l).mpr rfl⟩
  have hcompat (i j : L) (p : X) (hp : p ∈ frontier P)
      (hi : p ∈ E i) (hj : p ∈ E j) : i = j := by
    obtain ⟨U,l,hU,hpU,hl⟩ := localValue p hp
    exact ((localClosure p hp U l hU hpU hl i).mp hi).trans
      ((localClosure p hp U l hU hpU hl j).mp hj).symm
  obtain ⟨l,hall,_⟩ := FiniteClosedCover.unique_cover (frontier P) E hconn hne
    (fun _ => isClosed_closure) hcover hcompat
  refine ⟨l,?_⟩
  intro p hp
  obtain ⟨U,k,hU,hpU,hk⟩ := localValue p hp
  have he : l = k := (localClosure p hp U k hU hpU hk l).mp (hall hp)
  exact ⟨U,hU,hpU,fun x hx => (hk x hx).trans he.symm⟩

end PolygonDissection.BoundaryParityTrace

