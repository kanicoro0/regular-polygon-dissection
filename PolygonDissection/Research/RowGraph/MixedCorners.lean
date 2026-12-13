import PolygonDissection.Research.RowGraph.TransferBound
import PolygonDissection.Research.RowGraph.UnitArm
import PolygonDissection.Research.RowGraph.ThreeElements

/-! # The mixed trees consume every available endpoint of a short arm -/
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

/-- The union of all vertex components meeting a triangle corner. -/
def hasTip (x : D.V) : Prop := 0 < D.r (D.cluster x)

omit pos eq three in
theorem right_count_on (M : Finset D.Cluster) :
    ∑ C ∈ M, D.sCount C = #{x ∈ D.rightSet | D.cluster x ∈ M} := by
  have h (C) : D.sCount C = #{x ∈ D.rightSet | D.cluster x = C} := by
    apply congrArg Finset.card
    ext x
    rw [mem_inter,mem_filter,D.cluster_iff,and_comm]
  simp_rw [h]
  convert sum_card_fiberwise_eq_card_filter D.rightSet M D.cluster using 1
  congr 1
  ext
  simp

include D pos eq three

theorem right_small (j : Loose D.s) : span D.s j ≤ 1 :=
  D.right.span_bound _ _ (saturated D pos eq three).2 hexagon_regular.2.2.toEquilateral j

/-- Two short arms cross. All four ends are on mixed trees,
which together contain just three original hexagon corners. -/
theorem full_transfers :
    (D.shortIntervals 1).card = 2 ∧
    (∀ i ∈ D.shortIntervals 1, (∃ j, D.paired (.inl i) = .inr j) ∧
      ∀ b, hasTip D (D.site (.inl i,b))) ∧
    (D.rightSet.filter (hasTip D)).card = 3 := by
  let M := univ.filter fun C => 0 < D.r C
  have size : ∑ C, D.r C = 3 :=
    (D.sum_card _).trans (D.left_size (triangle_regular pos).2.2.toEquiangular)
  have total : ∑ C ∈ M, D.r C = 3 := by
    rw [← size]
    exact sum_subset (subset_univ _) (fun C _ m =>
      Nat.eq_zero_of_not_pos fun h => m (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨W,x,y⟩ := (unit_mixed D pos eq three).2
  have trees (C) (m : C ∈ M) :
      D.disk C ∧ 0 < D.r C ∧ 0 < D.sCount C ∧ D.r C + D.sCount C = 3 := by
    have r := (mem_filter.mp m).2
    obtain ⟨t,e,_⟩ := (palette D pos eq three C).resolve_right (by rintro ⟨u,_⟩;omega)
    refine ⟨t,r,?_,e⟩
    by_cases a : W = C
    · exact a ▸ y
    have h := x.trans_le (single_le_sum (s := univ.erase C) (f := D.r) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨a,mem_univ _⟩))
    have add := sum_erase_add _ D.r (mem_univ C)
    omega
  have lo : 2 ≤ M.card := by
    have h : ∑ C ∈ M, D.r C ≤ ∑ _ ∈ M, 2 :=
      sum_le_sum (fun C m => by have := trees C m; omega)
    rw [total,sum_const,smul_eq_mul] at h
    omega
  have b := right_small D pos eq three
  have hi := D.short_bound b (by nlinarith : 2 * 1 < a) (triangle_regular pos).2.2.toEquilateral
    (saturated D pos eq three).1 (split_all D pos eq)
  rw [sides D pos eq three] at hi
  obtain ⟨n,u⟩ := D.transfer_bound M (fun C m => (trees C m).imp_right fun h => ⟨h.1,h.2.1⟩)
    _ (D.eligible b)
  refine ⟨by omega,fun i h => (u (by omega) i h).imp_right (fun m j => by
    have g := mem_filter.mp (m j)
    exact g.2),?_⟩
  have count := right_count_on D M
  have t := sum_congr (s₁ := M) rfl (fun C h => (trees C h).2.2.2)
  rw [sum_add_distrib,total,count,sum_const,smul_eq_mul] at t
  have k : D.rightSet.filter (fun x => D.cluster x ∈ M) = D.rightSet.filter (hasTip D) := by
    ext x
    simp only [M,hasTip,mem_filter,mem_univ,true_and]
  rw [k] at t
  omega

/-- At most one side of the triangle has a seam off this union. -/
theorem exceptional_seam : ∃ u : L, ∀ s : L, D.r (D.cluster (D.mid₁ s)) = 0 → s = u := by
  obtain ⟨size,hit,_⟩ := full_transfers D pos eq three
  obtain ⟨i,j,mi,mj,n⟩ := one_lt_card_iff.mp (show 1 < (D.shortIntervals 1).card by omega)
  have h (s : L) (b) (m : I s b ∈ D.shortIntervals 1) : 0 < D.r (D.cluster (D.mid₁ s)) := by
    rw [← D.mid_hue₁ (saturated D pos eq three).1 (split_all D pos eq s) b]
    exact (hit _ m).2 _
  obtain ⟨s,b,rfl⟩ := D.left.every_interval _ _ (saturated D pos eq three).1 i
  obtain ⟨t,c,rfl⟩ := D.left.every_interval _ _ (saturated D pos eq three).1 j
  have st : s ≠ t := by
    rintro rfl
    have e : c = !b := Bool.eq_not_of_ne (fun e => n (by rw [e]))
    subst c
    have l := (mem_filter.mp mi).2
    have r := (mem_filter.mp mj).2
    nlinarith [complement D pos eq three s b]
  obtain ⟨u,_,_,all⟩ := third_of_three (sides D pos eq three) st
  exact ⟨u,fun s e => ((all s).resolve_left (by rintro rfl; exact (h _ _ mi).ne' e)).resolve_left
    (by rintro rfl; exact (h _ _ mj).ne' e)⟩

end
end PolygonDissection.Research.RowGraph.Hex
