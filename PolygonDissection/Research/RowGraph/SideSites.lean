import PolygonDissection.Research.RowGraph.FaceWalk
import PolygonDissection.Research.RowGraph.BoundaryPairs
import PolygonDissection.Research.RowGraph.JointBudget

/-! # Original corners and seams as positions of the same vertex graph -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
local notation "W" => D.wiring one_pos

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs

def end₁ (s : L) (b : Bool) := D.site (.inl (I s b),b)
def end₂ (s : R) (b : Bool) := D.site (.inr (J₀ s b),b)
def mid₁ (s : L) := D.site (.inl (I s false),true)
def mid₂ (s : R) := D.site (.inr (J₀ s false),true)

theorem end₁_point (s : L) (b) : D.point (D.end₁ s b) = extreme D.t s b :=
  outer_foot D.t D.ht s b
theorem end₂_point (s : R) (b) : D.point (D.end₂ s b) = extreme D.s s b :=
  outer_foot D.s D.hs s b
theorem mid₁_point (s : L) : D.point (D.mid₁ s) = seam D.t D.ht s :=
  congrArg D.t.edges.q (start_end _ _ _)
theorem mid₂_point (s : R) : D.point (D.mid₂ s) = seam D.s D.hs s :=
  congrArg D.s.edges.q (start_end _ _ _)

theorem end₁_mem (s : L) (b) : D.end₁ s b ∈ D.leftSet :=
  (D.mem_left _).mpr ⟨rfl,(D.end₁_point s b).symm ▸ D.left.extreme_corner D.t s b⟩
theorem end₂_mem (s : R) (b) : D.end₂ s b ∈ D.rightSet :=
  (D.mem_right _).mpr ⟨rfl,(D.end₂_point s b).symm ▸ D.right.extreme_corner D.s s b⟩

theorem _root_.PolygonDissection.Research.RowGraph.Tiling.extreme_step
    (w : LeafRawPlacement.Raw (CommonEdgeOwners.withExterior H P)) (s : Side w) :
    extreme w (faceStep w none s) true = extreme w s false := rfl

theorem end₁_step (s : L) : D.end₁ (faceStep D.t none s) true = D.end₁ s false :=
  D.ext_vertex (((D.mem_left _).mp (D.end₁_mem _ _)).1.trans
    ((D.mem_left _).mp (D.end₁_mem _ _)).1.symm)
    ((D.end₁_point _ _).trans ((extreme_step D.t s).trans (D.end₁_point _ _).symm))

theorem end₂_step (s : R) : D.end₂ (faceStep D.s none s) true = D.end₂ s false :=
  D.ext_vertex (((D.mem_right _).mp (D.end₂_mem _ _)).1.trans
    ((D.mem_right _).mp (D.end₂_mem _ _)).1.symm)
    ((D.end₂_point _ _).trans ((extreme_step D.s s).trans (D.end₂_point _ _).symm))

theorem end₁_ne (s : L) : D.end₁ s false ≠ D.end₁ s true := by
  intro e
  have h := congrArg D.point e
  rw [end₁_point,end₁_point] at h
  exact ends_ne _ _ h

theorem end₂_ne (s : R) : D.end₂ s false ≠ D.end₂ s true := by
  intro e
  have h := congrArg D.point e
  rw [end₂_point,end₂_point] at h
  exact ends_ne _ _ h

theorem end₁_all {x} (hx : x ∈ D.leftSet) (b : Bool) : ∃ s, D.end₁ s b = x := by
  obtain ⟨e,h⟩ := (D.mem_left _).mp hx
  obtain ⟨s,hs⟩ := (D.left.cornerEnd D.t b).surjective ⟨_,h⟩
  refine ⟨s,D.ext_vertex e.symm ?_⟩
  rw [D.end₁_point,← D.left.corner_end_eq D.t]
  exact congrArg Subtype.val hs

theorem end₂_all {x} (hx : x ∈ D.rightSet) (b : Bool) : ∃ s, D.end₂ s b = x := by
  obtain ⟨e,h⟩ := (D.mem_right _).mp hx
  obtain ⟨s,hs⟩ := (D.right.cornerEnd D.s b).surjective ⟨_,h⟩
  refine ⟨s,D.ext_vertex e.symm ?_⟩
  rw [D.end₂_point,← D.right.corner_end_eq D.s]
  exact congrArg Subtype.val hs

theorem end₁_inj {s t : L} {b} (e : D.end₁ s b = D.end₁ t b) : s = t :=
  D.left.extreme_unique D.t ((D.end₁_point _ _).symm.trans
    ((congrArg D.point e).trans (D.end₁_point _ _)))

theorem end₂_inj {s t : R} {b} (e : D.end₂ s b = D.end₂ t b) : s = t :=
  D.right.extreme_unique D.s ((D.end₂_point _ _).symm.trans
    ((congrArg D.point e).trans (D.end₂_point _ _)))

theorem mid₁_mem {s : L} (p : s ∈ splitSides D.t D.ht) :
    D.mid₁ s ∈ D.marks ∧ D.mid₁ s ∈ D.joints false := by
  rw [D.mark₁ _ (by rfl),D.mem_joints,D.mid₁_point]
  exact ⟨(Tiling.mem_marks _).mp (D.left.seam_mark _ _ p),rfl,D.left.seam_joint _ _ p⟩

theorem mid₂_mem {s : R} (p : s ∈ splitSides D.s D.hs) :
    D.mid₂ s ∈ D.marks ∧ D.mid₂ s ∈ D.joints true := by
  rw [D.mark₂ _ (by rfl),D.mem_joints,D.mid₂_point]
  exact ⟨(Tiling.mem_marks _).mp (D.right.seam_mark _ _ p),rfl,D.right.seam_joint _ _ p⟩

theorem mid₁_inj {s t : L} (p : s ∈ splitSides D.t D.ht) (q : t ∈ splitSides D.t D.ht)
    (e : D.mid₁ s = D.mid₁ t) : s = t :=
  D.left.seam_unique D.t D.ht p q ((D.mid₁_point _).symm.trans
    ((congrArg D.point e).trans (D.mid₁_point _)))

theorem mid₂_inj {s t : R} (p : s ∈ splitSides D.s D.hs) (q : t ∈ splitSides D.s D.hs)
    (e : D.mid₂ s = D.mid₂ t) : s = t :=
  D.right.seam_unique D.s D.hs p q ((D.mid₂_point _).symm.trans
    ((congrArg D.point e).trans (D.mid₂_point _)))

variable (ht : (splitSides D.t D.ht).card = (Tiling.marks D.t).card)
    (hs : (splitSides D.s D.hs).card = (Tiling.marks D.s).card)
include ht in
theorem mid₁_site {s : L} (p : s ∈ splitSides D.t D.ht) (b) :
    D.site (.inl (I s b),!b) = D.mid₁ s := by
  refine D.ext_vertex ?_ ?_
  · rfl
  rw [D.mid₁_point]
  exact D.left.inner_foot _ _ ht p b

include hs in
theorem mid₂_site {s : R} (p : s ∈ splitSides D.s D.hs) (b) :
    D.site (.inr (J₀ s b),!b) = D.mid₂ s := by
  refine D.ext_vertex ?_ ?_
  · rfl
  rw [D.mid₂_point]
  exact D.right.inner_foot _ _ hs p b

include ht hs in
theorem mid_all {x : D.V} (h : x ∈ D.marks) :
    (∃ s ∈ splitSides D.t D.ht, D.mid₁ s = x) ∨
    (∃ s ∈ splitSides D.s D.hs, D.mid₂ s = x) := by
  cases e : D.side x
  · obtain ⟨s,p,q⟩ := D.left.seam_onto _ _ ht
      ((Tiling.mem_marks _).mpr ((D.mark₁ x e).mp h))
    exact .inl ⟨s,p,D.ext_vertex e.symm ((D.mid₁_point _).trans q)⟩
  obtain ⟨s,p,q⟩ := D.right.seam_onto _ _ hs
    ((Tiling.mem_marks _).mpr ((D.mark₂ x e).mp h))
  exact .inr ⟨s,p,D.ext_vertex e.symm ((D.mid₂_point _).trans q)⟩

end
end PolygonDissection.Research.RowGraph.Diagram
