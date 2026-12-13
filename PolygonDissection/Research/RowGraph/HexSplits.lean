import PolygonDissection.Research.RowGraph.UniquePair
import PolygonDissection.Research.RowGraph.HexBudget

/-! # How many sides of the hexagon are split?

Count the actual owners of the unsplit sides. In the triangular case
the open rim joints already use up the entire two-placement budget.
-/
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

def held (R : Set Plane) := univ.filter (Owns R)

theorem holds {R} : i ∈ held R ↔ Owns R i := by simp [held]

theorem complete_count (B : Tiling hexagon Q) (w : LeafRawPlacement.Raw
    (CommonEdgeOwners.withExterior hexagon Q)) :
    6 ≤ (splitSides w (B.rays w)).card + ∑ k, (held (Q k)).card := by
  let S := splitSides w (B.rays w)
  let f := B.sideNumber w (by exact one_ne_zero) (by decide)
  have sub : univ ⊆ S.image f.symm ∪ univ.biUnion (fun k => held (Q k)) := by
    intro i _
    by_cases m : f i ∈ S
    · exact mem_union_left _ (mem_image.mpr ⟨f i,m,f.symm_apply_apply i⟩)
    obtain ⟨k,_,e,_⟩ := B.complete_side w (B.rays w) (s := f i) m
    unfold f at e
    rw [B.side_p w one_ne_zero (by decide),B.side_q w one_ne_zero (by decide),next_six] at e
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,holds.mpr e⟩)
  have n := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_biUnion_le))
  rwa [card_univ,Fintype.card_fin] at n

include D pos eq three
theorem count_pair (k : K) : (held (Q k)).card ≤ 2 := by
  by_cases h : 1 < (held (Q k)).card
  · obtain ⟨i,j,x,y,n⟩ := one_lt_card_iff.mp h
    obtain ⟨t,r⟩ := assigned D pos eq three k
    have u := (pair_shape D pos eq three r n (holds.mp x) (holds.mp y)).1
    have sub : held (Q k) ⊆ {i,j} := by
      intro l hl
      simpa only [mem_insert,mem_singleton] using u l (holds.mp hl)
    exact (card_le_card sub).trans (by simp [n])
  omega

theorem rest_single (d : 1 < (held (Q k)).card) {j : K} (ne : j ≠ k) :
    (held (Q j)).card ≤ 1 := by
  by_contra! h
  obtain ⟨i,l,x,y,n⟩ := one_lt_card_iff.mp d
  obtain ⟨p,q,u,v,m⟩ := one_lt_card_iff.mp h
  exact ne (unique_pair D pos eq three m (holds.mp u) (holds.mp v) n (holds.mp x) (holds.mp y))

theorem lower_splits : 2 ≤ (splitSides D.s D.hs).card := by
  have bound := complete_count D.right D.s
  have small : ∑ k, (held (Q k)).card ≤ 4 := by
    by_cases ex : ∃ k, 1 < (held (Q k)).card
    · obtain ⟨i,d⟩ := ex
      calc
        _ ≤ ∑ k : K, (1 + if i = k then 1 else 0 : ℕ) := by
          apply sum_le_sum
          intro k _
          split
          · exact count_pair D pos eq three k
          exact rest_single D pos eq three d (Ne.symm (by assumption))
        _ = 4 := by simp [sum_add_distrib,three]
    push_neg at ex
    exact (sum_le_sum (fun k (_ : k ∈ univ) => ex k)).trans (by simp [three])
  change 6 ≤ (splitSides D.s D.hs).card + _ at bound
  omega

theorem split_counts :
    (splitSides D.t D.ht).card = 3 ∧ (splitSides D.s D.hs).card = 2 ∧
    (marks D.t).card = 3 ∧ (marks D.s).card = 2 ∧ D.marks.card = 5 := by
  have p : (splitSides D.t D.ht).card = 3 :=
    D.left.three_splits D.t (triangle_regular pos).2.2 (small D eq) D.ht
  have m := lower_splits D pos eq three
  have l := D.left.split_le D.t D.ht
  have r := D.right.split_le D.s D.hs
  have b := D.hex_budget (triangle_regular pos).2.2.toEquiangular
    hexagon_regular.2.2.toEquiangular (.inl rfl) three
  have c := D.mark_count
  omega

theorem has_pair : ∃ (k : K) (i j : Fin 6), i ≠ j ∧ Owns (Q k) i ∧ Owns (Q k) j := by
  have p := (split_counts D pos eq three).2.1
  have r := complete_count D.right D.s
  change 6 ≤ (splitSides D.s D.hs).card + _ at r
  have e : ∃ k, 1 < (held (Q k)).card := by
    by_contra! h
    have n : ∑ k, (held (Q k)).card ≤ 3 :=
      (sum_le_sum (fun k (_ : k ∈ univ) => h k)).trans (by simp [three])
    omega
  obtain ⟨k,x⟩ := e
  obtain ⟨i,j,u,v,n⟩ := one_lt_card_iff.mp x
  exact ⟨k,i,j,n,holds.mp u,holds.mp v⟩

theorem rim_only :
    (∀ x : Loose D.t, Rim D.t x.val) ∧ (∀ x : Loose D.s, Rim D.s x.val) := by
  obtain ⟨p,q,u,v,_⟩ := split_counts D pos eq three
  exact ⟨D.left.all_rim D.t D.ht (p.trans u.symm),D.right.all_rim D.s D.hs (q.trans v.symm)⟩

end
end PolygonDissection.Research.RowGraph.Hex
