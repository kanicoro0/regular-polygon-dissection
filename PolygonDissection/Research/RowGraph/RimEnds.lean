import PolygonDissection.Research.RowGraph.SplitSides

/-! # The actual intervals at the two ends of each host side

The first and the last interval are distinct exactly on split
sides. If all marks are already used to split sides, these intervals
exhaust all free edges. No maximal run data are assumed.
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
local notation "F" => Loose w

def nearEnd (s : Side w) (b : Bool) : F :=
  if b then gap w h s else roll w h (gap w h s)

def extreme (s : Side w) (b : Bool) := if b then w.edges.p s.val else w.edges.q s.val

def seam (s : Side w) := w.edges.q (lead w h s)

def span (i : F) := Real.sqrt (sqDist (w.edges.p i.val) (w.edges.q i.val))

theorem start_end (s : Side w) : (nearEnd w h s false).val = σ s.val := roll_gap w h s

theorem end_start (s : Side w) : σ (nearEnd w h s true).val = s.val :=
  gap_follow w h s

theorem same_end (s : Side w) (b : Bool) : (σ).SameCycle s.val (nearEnd w h s b).val := by
  cases b
  · rw [start_end];exact sameCycle_apply_right.mpr .rfl
  exact sameCycle_inv_apply_right.mpr .rfl

theorem outer_foot (s : Side w) (b : Bool) :
    foot w ((nearEnd w h s b).val,b) = extreme w s b := by
  cases b
  · exact (gap_reset w h s).2
  exact (gap_reset w h s).1

theorem ends_ne (s : Side w) : extreme w s false ≠ extreme w s true :=
  (w.edges.edge s.val).1.symm

theorem split_iff (s : Side w) :
    s ∈ splitSides w h ↔ nearEnd w h s false ≠ nearEnd w h s true := by
  rw [mem_split,Ne,Ne]
  apply not_congr
  have e : nearEnd w h s false = nearEnd w h s true ↔
      σ (nearEnd w h s false).val = σ (nearEnd w h s true).val :=
    Subtype.ext_iff.trans (σ).injective.eq_iff.symm
  rw [end_start,start_end] at e
  exact e.symm

theorem single_end {s : Side w} (one : s ∉ splitSides w h) (b c) :
    nearEnd w h s b = nearEnd w h s c := by
  have e := not_not.mp (mt (split_iff w h s).mpr one)
  cases b <;> cases c <;> first | rfl | exact e | exact e.symm

include B

theorem extreme_corner (s : Side w) (b : Bool) : extreme w s b ∈ corners w := by
  cases b
  · exact B.corner_out w _ s.property
  exact B.corner_in w _ s.property

theorem near_unique {s t : Side w} {b c} (e : nearEnd w h s b = nearEnd w h t c) : s = t := by
  apply Subtype.ext
  apply B.exterior_unique w h _ s.property t.property
  have r := same_end w h s b
  rw [e] at r
  exact r.trans (same_end w h t c).symm

theorem seam_mark {s : Side w} (split : s ∈ splitSides w h) : seam w h s ∈ marks w :=
  (mem_marks w).mpr (B.real_mark w h (s := s) (sameCycle_apply_right.mpr .rfl)
    (lead_ne w h s) ((mem_split w h).mp split))

theorem seam_unique {s t : Side w} (hs : s ∈ splitSides w h) (ht : t ∈ splitSides w h)
    (e : seam w h s = seam w h t) : s = t := by
  have g {x} (p : x ∈ splitSides w h) :=
    (mem_links w h).mp (B.first_links w h (mem_image_of_mem (lead w h) p))
  exact lead_injective w h (B.real_mark_injective w h (g hs) (g ht) e)

variable (sat : (splitSides w h).card = (marks w).card)
include sat

theorem split_next {s : Side w} (p : s ∈ splitSides w h) :
    σ (nearEnd w h s false).val = (nearEnd w h s true).val := by
  apply (σ).injective
  rw [end_start,start_end]
  exact B.chain_two w h sat s p

theorem inner_foot {s : Side w} (p : s ∈ splitSides w h) (b : Bool) :
    foot w ((nearEnd w h s b).val,!b) = seam w h s := by
  cases b
  · exact congrArg w.edges.q (start_end w h s)
  change w.edges.p (nearEnd w h s true).val = _
  rw [← B.split_next w h sat p,follow_point,start_end]
  rfl

theorem every_interval (i : F) : ∃ s b, nearEnd w h s b = i := by
  obtain ⟨j,a,t⟩ := (B.rim_cycle w h).mp (B.all_rim w h sat i)
  let s : Side w := ⟨j,t⟩
  let x := nearEnd w h s false
  let y := nearEnd w h s true
  have step : σ x.val = j ∨ σ x.val = y.val := by
    by_cases sp : s ∈ splitSides w h
    · exact .inr (B.split_next w h sat sp)
    rw [show x.val = σ s.val from start_end w h s]
    exact .inl (not_not.mp (mt (mem_split w h).mpr sp))
  have options := along_cycle a.symm (P := fun z => z = j ∨ z = x.val ∨ z = y.val)
    (.inl rfl) (by
      rintro z _ (rfl|rfl|rfl)
      · exact .inr (.inl (start_end w h s).symm)
      · exact step.imp_right Or.inr
      exact .inl (end_start w h s))
  rcases options with e|e|e
  · exact (i.property.1 (e.symm ▸ t)).elim
  · exact ⟨s,false,Subtype.ext e.symm⟩
  exact ⟨s,true,Subtype.ext e.symm⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
