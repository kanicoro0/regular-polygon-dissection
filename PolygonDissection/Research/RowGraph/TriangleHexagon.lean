import PolygonDissection.Research.RowGraph.LastSeam

/-! # No three simple polygon pieces for a triangle and a hexagon -/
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
theorem right_tree (s : R) (b) : D.disk (D.cluster (D.end₂ s b)) := by
  have h : 0 < D.sCount (D.cluster (D.end₂ s b)) := card_pos.mpr
    ⟨_,mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,D.end₂_mem s b⟩⟩
  exact ((palette D pos eq three _).resolve_right (fun k => Nat.ne_of_gt h k.2.1)).1

/-- At least one of the two portions of this side cannot cross,
since the unit interval accounts for one of the two transfers.
Its partner has to be the other portion. -/
theorem tied_seam {t : R} (tp : t ∈ splitSides D.s D.hs)
    (tree : D.disk (D.cluster (D.mid₂ t)))
    (only : ∀ s ∈ splitSides D.s D.hs, D.disk (D.cluster (D.mid₂ s)) → s = t) :
    D.paired (.inr (J₀ t false)) = .inr (J₀ t true) := by
  have r := (saturated D pos eq three).2
  obtain ⟨i,u⟩ := (unit_mixed D pos eq three).1
  obtain ⟨x,hx⟩ := card_eq_one.mp (show ((D.shortIntervals 1).erase i).card = 1 by
    have mi : i ∈ D.shortIntervals 1 := mem_filter.mpr ⟨mem_univ _,u.le⟩
    rw [card_erase_of_mem mi,(full_transfers D pos eq three).1])
  obtain ⟨c,n⟩ : ∃ c, D.paired (.inr (J₀ t c)) ≠ .inl x := by
    by_contra! no
    exact (split_iff _ _ t).mp tp (Sum.inr.inj
      (D.paired_inv.injective ((no false).trans (no true).symm)))
  suffices D.paired (.inr (J₀ t c)) = .inr (J₀ t (!c)) by
    cases c
    · exact this
    exact D.paired_symm this
  have len : span D.s (J₀ t c) < 1 :=
    (lt_add_of_pos_right _ (span_pos D.s _)).trans_eq
      (D.right.span_pair _ _ r hexagon_regular.2.2.toEquilateral tp c)
  have same := D.paired_span (.inr (J₀ t c))
  rw [D.span₂] at same
  cases h : D.paired (.inr (J₀ t c)) with
  | inl j =>
    rw [h,D.span₁] at same
    have lt := same.trans_lt len
    have m : j ∈ (D.shortIntervals 1).erase i := mem_erase.mpr
      ⟨by rintro rfl;exact lt.ne u,mem_filter.mpr ⟨mem_univ _,lt.le⟩⟩
    rw [hx,mem_singleton] at m
    exact (n (h.trans (congrArg Sum.inl m))).elim
  | inr j =>
    obtain ⟨s,b,rfl⟩ := D.right.every_interval _ _ r j
    rw [h,D.span₂] at same
    have sp : s ∈ splitSides D.s D.hs := by
      by_contra no
      exact len.ne (same.symm.trans (D.right.span_single _ _ hexagon_regular.2.2.toEquilateral no b))
    have hit : D.disk (D.hue (.inr (J₀ s b)) (!b)) := by
      rcases D.matched h c b with l|l
      · rwa [← l.2,D.mid_hue₂ r tp]
      rw [← l.1]
      exact right_tree D pos eq three t c
    rw [D.mid_hue₂ r sp] at hit
    have st := only s sp hit
    subst s
    have e : b = !c := Bool.eq_not_of_ne (by rintro rfl;exact D.paired_ne _ h)
    rw [e]

omit pos eq three in
/-- Fewer than four original vertices cannot support three sides. -/
theorem few_corners (B : Finset D.V) (small : B.card ≤ 3) {s t u : R}
    (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u)
    (mem : ∀ i ∈ ({s,t,u} : Finset R), ∀ b, D.end₂ i b ∈ B) : False := by
  have e : ({s,t,u} : Finset R).card = 3 := by simp [st,su,tu]
  have six : Fintype.card R = 6 := by
    rw [← Nat.card_eq_fintype_card,D.right.side_count D.s,← D.right_count,
      D.right_size hexagon_regular.2.2.toEquiangular]
  have lt := face_incidence_lt D.s none (t := B) (fun i => D.end₂ i true)
    (fun _ _ h => D.end₂_inj h) (insert_nonempty s {t,u}) (by
      change _ < Fintype.card R
      rw [e,six]; decide)
    (fun i h => ⟨mem i h true,by simpa only [D.end₂_step] using mem i h false⟩)
  omega

theorem triangle_impossible : False := by
  obtain ⟨v,hv,h,only⟩ := unique_tree_seam D pos eq three
  have disk (x) (e : hasTip D x) : D.disk (D.cluster x) :=
    ((palette D pos eq three _).resolve_right (fun q => (Nat.ne_of_gt e) q.1)).1
  have tree := disk _ h
  have pair := tied_seam D pos eq three hv tree only
  have r := (saturated D pos eq three).2
  have last := D.paired_seam r hv tree pair
  obtain ⟨size,hit,small⟩ := full_transfers D pos eq three
  have cross (i) (m : i ∈ D.shortIntervals 1) :
      ∃ s : R, D.paired (.inl i) = .inr (J₀ s false) ∧ s ≠ v ∧ ∀ b, hasTip D (D.end₂ s b) := by
    obtain ⟨⟨j,p⟩,a⟩ := hit i m
    obtain ⟨s,c,rfl⟩ := D.right.every_interval _ _ r j
    have both (b) : 0 < D.r (D.hue (.inr (J₀ s c)) b) := by
      rcases D.matched p false b with x|x
      · rw [← x.1];exact a _
      rw [← x.2];exact a _
    have ne : s ≠ v := by
      rintro rfl
      have t := D.paired_symm p
      cases c
      · rw [pair] at t; contradiction
      rw [D.paired_symm pair] at t; contradiction
    have ns : s ∉ splitSides D.s D.hs := by
      intro sp
      have e := both (!c)
      rw [D.mid_hue₂ r sp] at e
      exact ne (only s sp (disk _ e))
    refine ⟨s,by rwa [single_end _ _ ns false c],ne,fun b => ?_⟩
    have e := both b
    rw [single_end _ _ ns c b] at e
    exact e
  obtain ⟨i,j,mi,mj,n⟩ := one_lt_card_iff.mp (show 1 < (D.shortIntervals 1).card by omega)
  obtain ⟨s,p,sv,l⟩ := cross i mi
  obtain ⟨t,q,tv,k⟩ := cross j mj
  have st : s ≠ t := by
    rintro rfl
    exact n (Sum.inl.inj (D.paired_inv.injective (p.trans q.symm)))
  let B := D.rightSet.filter (hasTip D)
  change B.card = 3 at small
  have mem (x) (e : x ∈ ({s,t,v} : Finset R)) (b) : D.end₂ x b ∈ B := by
    refine mem_filter.mpr ⟨D.end₂_mem _ _,?_⟩
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · exact l b
    · exact k b
    rwa [hasTip,last]
  exact few_corners D B small.le st sv tv mem

end
end PolygonDissection.Research.RowGraph.Hex

namespace PolygonDissection.Research.RowGraph
open ProblemStatement RegularHull

theorem no_triangle_hexagon {H G : Set Plane} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)
    (a : Regular H 3 L) (b : Regular G 6 M) :
    ¬CommonDissection SimplePolygon H G 3 := by
  intro d
  obtain ⟨x,pos,eq,m⟩ := triangle_hexagon p q u v a b d
  obtain ⟨t,c,_⟩ := triangle_regular pos
  obtain ⟨s,r,_⟩ := hexagon_regular
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection t s c r m
  exact Hex.triangle_impossible D pos eq (Fintype.card_fin _)

end PolygonDissection.Research.RowGraph
