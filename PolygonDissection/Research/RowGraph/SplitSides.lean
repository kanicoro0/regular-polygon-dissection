import PolygonDissection.Research.RowGraph.SideChain

/-! # Sides split at an open point, and the budget they consume

Each side with two or more real edges has a first through link.
Equality leaves no internal free edges and no residual subdivision.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable (h : RayUnique w)
local notation "σ" => follow w h
open Equiv.Perm

open Finset

def splitSides := univ.filter (fun s : Side w => σ (σ s.val) ≠ s.val)

def links := univ.filter (fun x : X => ¬ Fold w h x)

def lead (s : Side w) := σ s.val

theorem lead_injective : Function.Injective (lead w h) :=
  fun _ _ e => Subtype.ext ((σ).injective e)

theorem mem_split {s : Side w} :
    s ∈ splitSides w h ↔ σ (σ s.val) ≠ s.val :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mem_links {j : X} : j ∈ links w h ↔ ¬ Fold w h j :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem lead_ne (s : Side w) : σ s.val ≠ s.val :=
  fun e => follow_owner w h _ (congrArg w.edges.owner e)

include B

theorem links_card : (links w h).card = (marks w).card := by
  apply card_bij (fun i _ => w.edges.q i)
  · intro i hi
    have f := (mem_links w h).mp hi
    obtain ⟨x,rfl,_⟩ := B.mark_real w h f
    exact (mem_marks w).mpr (B.through_mark w h (x := x) f)
  · intro i hi j hj
    exact B.real_mark_injective w h ((mem_links w h).mp hi) ((mem_links w h).mp hj)
  intro p hp
  obtain ⟨x,⟨f,q⟩,_⟩ := B.mark_through w h ((mem_marks w).mp hp)
  exact ⟨x.val,(mem_links w h).mpr f,q⟩

theorem link_iff {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    j ∈ links w h ↔ j ≠ s.val ∧ σ j ≠ s.val := by
  rw [mem_links,B.rim_fold w h ((B.rim_same w h same).mp (B.exterior_rim w s.property)),not_or]
  exact and_congr (not_congr ⟨fun e => (B.exterior_unique w h same s.property e).symm,
    fun e => by rw [e]; exact s.property⟩)
    (not_congr ⟨fun e => (B.exterior_unique w h
      (sameCycle_apply_right.mpr same) s.property e).symm,fun e => by rw [e]; exact s.property⟩)

theorem first_links : (splitSides w h).image (lead w h) ⊆ links w h := by
  intro x hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  exact (B.link_iff w h (s := s) (sameCycle_apply_right.mpr .rfl)).mpr
    ⟨lead_ne w h s,(mem_split w h).mp hs⟩

theorem split_le : (splitSides w h).card ≤ (marks w).card := by
  rw [← B.links_card w h,← Finset.card_image_of_injective _ (lead_injective w h)]
  exact card_le_card (B.first_links w h)

def leftover := links w h \ (splitSides w h).image (lead w h)

theorem leftover_count :
    (leftover w h).card + (splitSides w h).card = (marks w).card := by
  rw [leftover,← B.links_card w h,← Finset.card_image_of_injective (splitSides w h) (lead_injective w h)]
  exact card_sdiff_add_card_eq_card (B.first_links w h)

omit B in
theorem leftover_of_real {x : X} (j : σ x ∈ links w h) (real : w.edges.owner x ≠ none) :
    σ x ∈ leftover w h := by
  apply mem_sdiff.mpr
  refine ⟨j,?_⟩
  rintro ht
  obtain ⟨s,_,e⟩ := mem_image.mp ht
  exact real (((σ).injective e).symm ▸ s.property)

theorem all_rim (eq : (splitSides w h).card = (marks w).card) (x : Loose w) :
    Rim w x.val := by
  by_contra no
  obtain ⟨y,same,mark⟩ := B.internal_mark w h no
  have hy : y.val ∈ links w h := (mem_links w h).mpr mark
  have sub := B.first_links w h
  have keys : (splitSides w h).image (lead w h) = links w h :=
    eq_of_subset_of_card_le sub (by
      rw [B.links_card w h,Finset.card_image_of_injective _ (lead_injective w h),eq])
  rw [← keys] at hy
  obtain ⟨s,_,e⟩ := mem_image.mp hy
  apply no
  rw [B.rim_same w h ((roll_cycle w h x y).mp same),← e]
  exact (B.rim_same w h (sameCycle_apply_right.mpr .rfl)).mp (B.exterior_rim w s.property)

theorem chain_short (room : (marks w).card ≤ (splitSides w h).card + 1) (s : Side w)
    (split : s ∈ splitSides w h) :
    σ (σ (σ s.val)) = s.val ∨ σ (σ (σ (σ s.val))) = s.val := by
  by_contra! no
  have a := lead_ne w h s
  have b := (mem_split w h).mp split
  have u : (σ).SameCycle s.val (σ s.val) := sameCycle_apply_right.mpr .rfl
  have v := sameCycle_apply_right.mpr u
  have z := sameCycle_apply_right.mpr v
  have first := leftover_of_real w h ((B.link_iff w h (s := s) v).mpr ⟨b,no.1⟩)
    (B.chain_real w h (s := s) u a)
  have second := leftover_of_real w h ((B.link_iff w h (s := s) z).mpr no)
    (B.chain_real w h (s := s) v b)
  have few : (leftover w h).card ≤ 1 := by have := B.leftover_count w h; omega
  have e := card_le_one.mp few _ first _ second
  exact a ((σ).injective ((σ).injective e.symm))

theorem chain_two (eq : (splitSides w h).card = (marks w).card) (s : Side w)
    (split : s ∈ splitSides w h) : σ (σ (σ s.val)) = s.val := by
  by_contra no
  have u : (σ).SameCycle s.val (σ s.val) := sameCycle_apply_right.mpr .rfl
  have first := leftover_of_real w h
    ((B.link_iff w h (s := s) (sameCycle_apply_right.mpr u)).mpr ⟨(mem_split w h).mp split,no⟩)
    (B.chain_real w h (s := s) u (lead_ne w h s))
  have := card_pos.mpr ⟨_,first⟩
  have := B.leftover_count w h
  omega

end Tiling

end
end PolygonDissection.Research.RowGraph
