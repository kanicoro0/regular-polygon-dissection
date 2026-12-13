import PolygonDissection.Research.RowGraph.RimContact
import PolygonDissection.Research.Filling.Domains

/-! # A barrier in a three-piece tiling

A continuous scalar function whose zeros cannot be interior to any
piece separates the strictly positive and strictly negative parts of
the outer rim by connectedness of the interior.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
variable {K : Type*} {H : Set Plane} {P : K → Set Plane} (B : Tiling H P)
    {g : Plane → ℝ}
open SimplePolygonLocal

theorem sign_on_boundary (h : SimplePolygon H) (ct : Continuous g)
    (avoid : ∀ x ∈ interior H, g x ≠ 0) {x y : Plane}
    (u : x ∈ frontier H) (v : y ∈ frontier H) (a : g x < 0) (b : 0 < g y) : False := by
  let S := insert x (insert y (interior H))
  have sub : S ⊆ closure (interior H) := by
    rw [Secant.simple_regular _ h]
    exact insert_subset (h.1.isClosed.frontier_subset u)
      (insert_subset (h.1.isClosed.frontier_subset v) interior_subset)
  have con := (Filling.inside h).2.subset_closure (t := S)
    ((subset_insert _ _).trans (subset_insert _ _)) sub
  obtain ⟨z,hz,e⟩ := con.intermediate_value (show x ∈ S by simp [S])
    (show y ∈ S by simp [S]) ct.continuousOn (show (0:ℝ) ∈ Icc (g x) (g y) from ⟨a.le,b.le⟩)
  rcases hz with rfl|rfl|k
  · exact a.ne e
  · exact b.ne' e
  exact avoid z k e

include B
theorem avoid_boundary {j : K} {x : Plane} (edge : x ∈ frontier (P j)) (i : K) :
    x ∉ interior (P i) := by
  rcases eq_or_ne j i with rfl|ne
  · exact edge.2
  have d := (B.disjoint ne).closure_left isOpen_interior
  rw [Secant.simple_regular _ (B.pieces j)] at d
  exact Set.disjoint_left.mp d ((B.pieces j).1.isClosed.frontier_subset edge)

theorem sign_separation {j : K} (ct : Continuous g)
    (wall : ∀ p ∈ H, g p = 0 → p ∈ frontier (P j)) {i k : K} {x y}
    (mx : x ∈ frontier H) (my : y ∈ frontier H) (hx : g x < 0) (hy : 0 < g y)
    (u : x ∈ P i) (v : y ∈ P k) : i ≠ k := by
  rintro rfl
  exact sign_on_boundary (B.pieces i) ct (fun t h ht =>
    B.avoid_boundary (wall t (B.piece_subset i (interior_subset h)) ht) i h)
    (B.on_piece mx i u) (B.on_piece my i v) hx hy

theorem one_half [Fintype K] (three : Fintype.card K = 3) {j : K} (ct : Continuous g)
    (wall : ∀ p ∈ H, g p = 0 → p ∈ frontier (P j)) :
    (∃ i, ∀ p ∈ frontier H, g p < 0 → p ∈ P i) ∨
    (∃ i, ∀ p ∈ frontier H, 0 < g p → p ∈ P i) := by
  have get {R : Plane → Prop} (no : ∀ i, ∃ p ∈ frontier H, R p ∧ p ∉ P i) :
      ∃ a b : K, a ≠ b ∧ ∀ i ∈ ({a,b} : Finset K), ∃ x ∈ frontier H, R x ∧ x ∈ P i := by
    have owner {p} (h : p ∈ frontier H) : ∃ i, p ∈ P i := by
      have m := B.host.1.isClosed.frontier_subset h
      rw [← B.cover] at m
      exact mem_iUnion.mp m
    haveI : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x,hx,h,_⟩ := no (Classical.arbitrary K)
    obtain ⟨a,u⟩ := owner hx
    obtain ⟨y,hy,k,n⟩ := no a
    obtain ⟨b,v⟩ := owner hy
    refine ⟨a,b,by rintro rfl; contradiction,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact ⟨x,hx,h,u⟩
    exact ⟨y,hy,k,v⟩
  by_contra! h
  obtain ⟨a,b,e,p⟩ := get (R := fun x => g x < 0) h.1
  obtain ⟨c,d,f,q⟩ := get (R := fun x => 0 < g x) h.2
  have dis : Disjoint ({a,b} : Finset K) {c,d} := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    obtain ⟨x,hx,r,u⟩ := p i hi
    obtain ⟨y,hy,s,v⟩ := q i hu
    exact B.sign_separation ct wall hx hy r s u v rfl
  have n := Finset.card_le_univ (({a,b} : Finset K) ∪ {c,d})
  rw [Finset.card_union_of_disjoint dis] at n
  simp [e,f,three] at n

end Tiling

end
end PolygonDissection.Research.RowGraph
