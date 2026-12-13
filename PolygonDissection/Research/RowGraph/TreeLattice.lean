import PolygonDissection.Research.RowGraph.ClusterPaths
import PolygonDissection.Research.RowGraph.Regular
import PolygonDissection.Research.RowGraph.Rooted
import PolygonDissection.Research.RowGraph.TreeDifferences

/-! # The local angle lattice and the number of owners on a vertex tree -/
namespace PolygonDissection.Research.RowGraph
open LeafComponentBalance LeafVDComponent CornerDeletion
open scoped Classical

/-- Only the signed vertex demands of this edge's own component enter
the cut calculation, even if all other components contain cycles. -/
theorem tree_subgroup_on {V E : Type*} [Fintype V] [Fintype E]
    (u v : E → V) (w : E → ℝ) (G : AddSubgroup ℝ)
    (e : E) (tree : rank u v (u e) = 0)
    (hd : ∀ x ∈ component u v (u e), demand u v w x ∈ G) : w e ∈ G := by
  obtain ⟨S,sub,ue,ve,other⟩ := single_cut u v e tree
  have h : ∑ x ∈ S, demand u v w x ∈ G := G.sum_mem (fun _ h => hd _ (sub h))
  rw [Rooted.demand_on,Finset.sum_eq_single_of_mem e (Finset.mem_univ e)] at h
  · simpa only [if_pos ue,if_neg ve,sub_zero] using h
  intro i _ hi
  simp only [other i hi,sub_self]

end PolygonDissection.Research.RowGraph

namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
open LeafAngleSupply LeafCornerOccurrences LeafTreeSupport LeafRigidCorners
open scoped Real

local notation "deg" => degree D.source D.target
local notation "mass" => angleSum D.source D.target D.angle
local notation "inc" => incident D.source D.target

variable {B : D.Cluster} (tree : D.disk B)

theorem stars (x) : deg x = (univ.filter (inc x)).card := by
  rw [degree,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : D.source e = x
  · simp [incident,h,show D.target e ≠ x from fun t => D.edge_ne _ (h.trans t.symm)]
  simp [incident,h]

theorem owners_bound (x) : deg x ≤ Fintype.card K := by
  have aux {R : K → Set Plane} (e : D.E ≃ IntrinsicCorner R)
      (h : ∀ i, inc x i ↔ (e i).val.2 = D.point x) : deg x ≤ Fintype.card K := by
    rw [D.stars,← card_univ]
    exact card_le_card_of_injOn (fun i => (e i).val.1) (fun _ _ => mem_univ _) (by
      intro i hi j hj eq
      exact e.injective (Subtype.ext (Prod.ext eq
        (((h i).mp (mem_filter.mp hi).2).trans ((h j).mp (mem_filter.mp hj).2).symm))))
  cases t : D.side x
  · exact aux D.leftCorner (D.source_iff x t)
  exact aux D.rightCorner (D.target_iff x t)

theorem angle_limit (e) : D.angle e < 2 := by
  unfold angle
  rw [div_lt_iff₀ Real.pi_pos,rawAngle_turn]
  exact (DirectedAngle.turn_range _ _).2

include tree in
theorem angle_lattice {t : ℝ} (local' : ∀ x ∈ B.val, ∃ z : ℤ, mass x = z * t)
    {x} (hx : x ∈ B.val) {e} (he : inc x e) : ∃ z : ℤ, D.angle e = z * t := by
  let r := D.source e
  have eq : D.cluster r = B := (D.cluster_iff _ _).mpr (he.elim
    (fun h => show D.source e ∈ B.val from h.symm ▸ hx) (fun h => (D.cluster_closed B e).mpr (h.symm ▸ hx)))
  have tr : rank D.source D.target r = 0 := (D.disk_iff r).mp (eq.symm ▸ tree)
  let A := AddSubgroup.zmultiples t
  have mem : D.angle e ∈ A := by
    apply tree_subgroup_on D.source D.target D.angle A e tr
    intro y hy
    have hm : y ∈ B.val := by rw [← eq]; exact hy
    obtain ⟨n,h⟩ := local' _ hm
    have g : mass y ∈ A := AddSubgroup.mem_zmultiples_iff.mpr ⟨n,by rw [zsmul_eq_mul,h]⟩
    rw [D.bipartite.demand_eq]
    split
    · exact A.neg_mem g
    exact g
  obtain ⟨z,h⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
  exact ⟨z,by rw [← zsmul_eq_mul,h]⟩

theorem angle_floor {x} {δ : ℝ} (h : ∀ e, inc x e → δ ≤ D.angle e) :
    (deg x : ℝ) * δ ≤ mass x ∧
    ((deg x : ℝ) * δ = mass x → ∀ e, inc x e → D.angle e = δ) := by
  let S := univ.filter (inc x)
  have b (e) (m : e ∈ S) := h e (mem_filter.mp m).2
  rw [D.stars,angleSum,← sum_filter,← nsmul_eq_mul,← sum_const]
  refine ⟨sum_le_sum b,fun eq e i => ?_⟩
  exact ((sum_eq_sum_iff_of_le b).mp eq e (mem_filter.mpr ⟨mem_univ _,i⟩)).symm

/-- Count a right angle once and a reflex right angle three times.
In particular the difference from the degree is twice a natural number. -/
theorem quarter_count {x} (h : ∀ e, inc x e → D.angle e = 1/2 ∨ D.angle e = 3/2) :
    ∃ k : ℕ, 2 * mass x = ((deg x + 2*k : ℕ) : ℝ) := by
  let S := univ.filter (inc x)
  have e (i) (hi : i ∈ S) :
      2 * D.angle i = 1 + if D.angle i = 3/2 then 2 else 0 := by
    rcases h i (mem_filter.mp hi).2 with m|m <;> rw [m] <;> norm_num
  refine ⟨(S.filter fun i => D.angle i = 3/2).card,?_⟩
  rw [D.stars,angleSum,← sum_filter,mul_sum,sum_congr rfl e,
    sum_add_distrib,← sum_filter,sum_const,sum_const]
  simp only [S,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm]

end
end PolygonDissection.Research.RowGraph.Diagram
