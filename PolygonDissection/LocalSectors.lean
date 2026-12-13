import PolygonDissection.LocalPolygonGeometry
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

open Set
namespace PolygonDissection.LocalSectors

def box (r : ℝ) : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
def inner (r : ℝ) : Set (ℝ × ℝ) := Ioo 0 r ×ˢ Ioo 0 r
def outer (r : ℝ) : Set (ℝ × ℝ) :=
  (Ioo (-r) 0 ×ˢ Ioo (-r) r) ∪ (Ioo (-r) r ×ˢ Ioo (-r) 0)
def rays : Set (ℝ × ℝ) := {p | (p.1 = 0 ∧ 0 ≤ p.2) ∨ (p.2 = 0 ∧ 0 ≤ p.1)}

theorem inner_preconnected (r : ℝ) : IsPreconnected (inner r) :=
  ((convex_Ioo (𝕜 := ℝ) 0 r).prod (convex_Ioo 0 r)).isPreconnected

theorem outer_preconnected {r : ℝ} (hr : 0 < r) : IsPreconnected (outer r) := by
  apply IsPreconnected.union (-r/2, -r/2)
  · constructor <;> constructor <;> dsimp <;> linarith
  · constructor <;> constructor <;> dsimp <;> linarith
  · exact ((convex_Ioo (𝕜 := ℝ) (-r) 0).prod (convex_Ioo (-r) r)).isPreconnected
  · exact ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected

theorem inner_nonempty {r : ℝ} (hr : 0 < r) : (inner r).Nonempty := by
  refine ⟨(r/2,r/2), ?_⟩
  constructor <;> constructor <;> dsimp <;> linarith

theorem outer_nonempty {r : ℝ} (hr : 0 < r) : (outer r).Nonempty := by
  refine ⟨(-r/2,-r/2), Or.inl ?_⟩
  constructor <;> constructor <;> dsimp <;> linarith

theorem sides_partition (r : ℝ) :
    box r \ rays = inner r ∪ outer r := by
  ext p
  simp only [box, inner, outer, rays, mem_diff, mem_prod, mem_Ioo, mem_setOf_eq, mem_union]
  constructor
  · rintro ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩, hn⟩
    by_cases hx : p.1 < 0
    · exact Or.inr (Or.inl ⟨⟨hx0,hx⟩,⟨hy0,hy1⟩⟩)
    by_cases hy : p.2 < 0
    · exact Or.inr (Or.inr ⟨⟨hx0,hx1⟩,⟨hy0,hy⟩⟩)
    have hxpos : 0 < p.1 := by
      have hne : p.1 ≠ 0 := fun h => hn (Or.inl ⟨h, le_of_not_gt hy⟩)
      exact lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hne)
    have hypos : 0 < p.2 := by
      have hne : p.2 ≠ 0 := fun h => hn (Or.inr ⟨h, le_of_lt hxpos⟩)
      exact lt_of_le_of_ne (le_of_not_gt hy) (Ne.symm hne)
    exact Or.inl ⟨⟨hxpos,hx1⟩,⟨hypos,hy1⟩⟩
  · rintro (⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ | ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ | ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩)
    all_goals constructor
    all_goals first | (constructor <;> constructor <;> linarith) | (rintro (h | h) <;> rcases h with ⟨h,h'⟩ <;> linarith)

theorem sides_disjoint (r : ℝ) : Disjoint (inner r) (outer r) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨⟨hx,_⟩,⟨hy,_⟩⟩ (h | h)
  · exact (not_lt_of_ge (le_of_lt hx)) h.1.2
  · exact (not_lt_of_ge (le_of_lt hy)) h.2.2

theorem rays_in_inner_closure {r : ℝ} (hr : 0 < r) :
    box r ∩ rays ⊆ closure (inner r) := by
  rw [inner, closure_prod_eq, closure_Ioo (ne_of_lt hr)]
  rintro p ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩, (⟨hx,hy⟩ | ⟨hy,hx⟩)⟩
  all_goals constructor <;> constructor <;> dsimp at * <;> linarith

theorem rays_in_outer_closure {r : ℝ} (hr : 0 < r) :
    box r ∩ rays ⊆ closure (outer r) := by
  rw [outer, closure_union, closure_prod_eq, closure_prod_eq,
    closure_Ioo (show -r ≠ 0 by linarith), closure_Ioo (show -r ≠ r by linarith)]
  rintro p ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩, (⟨hx,hy⟩ | ⟨hy,hx⟩)⟩
  · left
    constructor <;> constructor <;> dsimp at * <;> linarith
  · right
    constructor <;> constructor <;> dsimp at * <;> linarith

/-- The full local-side interface is constructed from the geometric boundary
identity in normalized independent-ray coordinates. -/
theorem local_sides_of_normalized_boundary (P : Set (ℝ × ℝ))
    {r : ℝ} (hr : 0 < r) (hchart : box r ∩ frontier P = box r ∩ rays) :
    ∃ U A B : Set (ℝ × ℝ), IsOpen U ∧ (0,0) ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  refine ⟨box r,inner r,outer r,isOpen_Ioo.prod isOpen_Ioo,?_,
    inner_preconnected r,outer_preconnected hr,?_,?_,?_⟩
  · constructor <;> constructor <;> dsimp <;> linarith
  · rw [← sides_partition]
    ext p
    have hp : (p ∈ box r ∧ p ∈ frontier P) ↔ (p ∈ box r ∧ p ∈ rays) :=
      Set.ext_iff.mp hchart p
    simp only [mem_diff]
    tauto
  · rw [hchart]
    exact rays_in_inner_closure hr
  · rw [hchart]
    exact rays_in_outer_closure hr

end PolygonDissection.LocalSectors

#print axioms PolygonDissection.LocalSectors.inner_preconnected

#print axioms PolygonDissection.LocalSectors.outer_preconnected

#print axioms PolygonDissection.LocalSectors.inner_nonempty

#print axioms PolygonDissection.LocalSectors.outer_nonempty

#print axioms PolygonDissection.LocalSectors.sides_partition

#print axioms PolygonDissection.LocalSectors.sides_disjoint

#print axioms PolygonDissection.LocalSectors.rays_in_inner_closure

#print axioms PolygonDissection.LocalSectors.rays_in_outer_closure

#print axioms PolygonDissection.LocalSectors.local_sides_of_normalized_boundary
