import PolygonDissection.Research.RowGraph.HexSplits
import PolygonDissection.Research.RowGraph.TreeSeam

/-! # A unit arm and a mixed vertex tree from the same double side -/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}

open Tiling EndpointGeometry Finset

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs

include D pos eq three

theorem saturated :
    (splitSides D.t D.ht).card = (marks D.t).card ∧
    (splitSides D.s D.hs).card = (marks D.s).card := by
  obtain ⟨p,q,u,v,_⟩ := split_counts D pos eq three
  exact ⟨p.trans u.symm,q.trans v.symm⟩

theorem palette (C : D.Cluster) :
    (D.disk C ∧ D.r C + D.sCount C = 3 ∧ (D.r C + D.eCount C) % 2 = 0) ∨
    (D.r C = 0 ∧ D.sCount C = 0 ∧ D.eCount C % 2 = 0) :=
  (D.triangle_palette (triangle_regular pos).2.2.toEquiangular
    hexagon_regular.2.2.toEquiangular three (split_counts D pos eq three).2.2.2.2 C).imp_right And.right

theorem unit_mixed :
    (∃ x : Loose D.t, span D.t x = 1) ∧
    (∃ C : D.Cluster, 0 < D.r C ∧ 0 < D.sCount C) := by
  obtain ⟨k,i,j,n,x,y⟩ := has_pair D pos eq three
  obtain ⟨t,h⟩ := assigned D pos eq three k
  obtain ⟨p,q,l,im,s⟩ := (pair_shape D pos eq three h n x y).2
  constructor
  · obtain ⟨u,v,m,_,_,r,g,_⟩ := to_arrow D pos eq three im s
    have e := s.2.2.1
    rw [← im,← g,(f k).preserves] at e
    have sub : segment ℝ (arm a (T a t) (T a u)) (T a t) ⊆ frontier (triangle a) :=
      (Convex.segment_subset (convex_segment (T a t) (T a u))
        (arm_in (show 1 ≤ a by nlinarith) _ _) (left_mem_segment ..)).trans
        (between_corners pos m).2.2.2.1
    obtain ⟨d,o,_⟩ := D.left.rim_interval D.t D.ht (RegularHull.reverse r.1) sub
    exact ⟨d,by rw [o,e,Real.sqrt_one]⟩
  have c := at_corner D.left D.t ((triangle_corners pos _).mpr ⟨t,rfl⟩) h
  obtain ⟨d,u⟩ := D.leftCorner.surjective ⟨(k,T a t),c⟩
  have v : D.point (D.target d) = V p := by
    change (f (D.leftCorner d).val.1).toEquiv (D.leftCorner d).val.2 = _
    rw [u]
    exact im
  have w : D.point (D.source d) = T a t := congrArg (fun x => x.val.2) u
  refine ⟨D.cluster (D.target d),card_pos.mpr ⟨D.source d,mem_inter.mpr
    ⟨(D.cluster_iff _ _).mp (D.cluster_edge d),(D.mem_left _).mpr ⟨rfl,?_⟩⟩⟩,
    card_pos.mpr ⟨D.target d,mem_inter.mpr
    ⟨(D.cluster_iff _ _).mp rfl,(D.mem_right _).mpr ⟨rfl,?_⟩⟩⟩⟩
  · rw [w,D.left.mem_corners]
    exact (triangle_corners pos _).mpr ⟨t,rfl⟩
  rw [v,D.right.mem_corners]
  exact at_vertex p

omit three in
theorem split_all (s : L) : s ∈ splitSides D.t D.ht :=
  D.left.apex_split D.t (triangle_regular pos).2.2 (small D eq) _ s

theorem sides : Fintype.card L = 3 := by
  rw [← card_univ,← show splitSides D.t D.ht = univ from eq_univ_of_forall (split_all D pos eq)]
  exact (split_counts D pos eq three).1

theorem complement (s : L) (b : Bool) :
    span D.t (I s b) + span D.t (I s (!b)) = a :=
  D.left.span_pair _ _ (saturated D pos eq three).1 (triangle_regular pos).2.2.toEquilateral
    (split_all D pos eq s) b

theorem over_unit {i : Loose D.t} (h : 1 < span D.t i) :
    ∃ s b, D.paired (.inl i) = .inl (I s b) ∧ 1 < span D.t (I s b) := by
  obtain ⟨l,r⟩ := saturated D pos eq three
  have w := D.paired_span (.inl i)
  rw [D.span₁] at w
  cases e : D.paired (.inl i) with
  | inl j =>
    obtain ⟨s,b,rfl⟩ := D.left.every_interval _ _ l j
    rw [e,D.span₁] at w
    exact ⟨s,b,rfl,w.symm ▸ h⟩
  | inr j =>
    rw [e,D.span₂] at w
    exact (not_le_of_gt h (w ▸ D.right.span_bound _ _ r hexagon_regular.2.2.toEquilateral j)).elim

theorem second_arm {s : L} {b : Bool} (e : span D.t (I s b) = 1) :
    ∃ t c, s ≠ t ∧ span D.t (I t c) = 1 ∧ D.paired (.inl (I s (!b))) = .inl (I t (!c)) := by
  have sum := complement D pos eq three s b
  obtain ⟨t,c,w,h⟩ := over_unit D pos eq three (i := I s (!b)) (by nlinarith)
  have len := D.paired_span (.inl (I s (!b)))
  rw [w,D.span₁,D.span₁] at len
  refine ⟨t,!c,?_,by linarith [complement D pos eq three t c],by rwa [Bool.not_not]⟩
  intro u
  subst t
  have d : c = !b := Bool.eq_not_of_ne (by
    rintro rfl
    exact h.ne e.symm)
  rw [d] at w
  exact D.paired_ne _ w

end
end PolygonDissection.Research.RowGraph.Hex
