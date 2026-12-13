import PolygonDissection.Research.RowGraph.TreeSeam

/-! # Balance of the two shores on a corner-free unicyclic component -/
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

variable (ht : (splitSides D.t D.ht).card = (Tiling.marks D.t).card)
    (hs : (splitSides D.s D.hs).card = (Tiling.marks D.s).card)

include ht hs in
theorem rim_site (i : D.Intervals) (b : Bool) :
    D.site (i,b) ∈ D.leftSet ∨ D.site (i,b) ∈ D.rightSet ∨ D.site (i,b) ∈ D.marks := by
  rcases i with i|i
  · obtain ⟨s,c,rfl⟩ := D.left.every_interval _ _ ht i
    by_cases e : b = c
    · exact .inl (by rw [e];exact D.end₁_mem s c)
    by_cases p : s ∈ splitSides D.t D.ht
    · exact .inr (.inr (by rw [Bool.eq_not_of_ne e,D.mid₁_site ht p];exact (D.mid₁_mem p).1))
    exact .inl (by rw [single_end _ _ p c b];exact D.end₁_mem s b)
  right
  obtain ⟨s,c,rfl⟩ := D.right.every_interval _ _ hs i
  by_cases e : b = c
  · exact .inl (by rw [e];exact D.end₂_mem s c)
  by_cases p : s ∈ splitSides D.s D.hs
  · exact .inr (by rw [Bool.eq_not_of_ne e,D.mid₂_site hs p];exact (D.mid₂_mem p).1)
  exact .inl (by rw [single_end _ _ p c b];exact D.end₂_mem s b)

variable {C : D.Cluster} (nl : D.r C = 0) (nr : D.sCount C = 0)
    (zero : chi D.source C.val = 0)

theorem joint_mark {k : Bool} (none : (C.val ∩ D.hostSet k).card = 0)
    {x : D.V} (hx : x ∈ C.val ∩ D.joints k) :
    D.cluster x = C ∧ x ∈ D.marks ∧ D.side x = k := by
  obtain ⟨m,j⟩ := mem_inter.mp hx
  refine ⟨(D.cluster_iff _ _).mpr m,(D.joint_type j).resolve_left ?_,((D.mem_joints _ _).mp j).1⟩
  exact fun e => (Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨m,e⟩⟩)) none

include ht hs nl nr zero in
theorem balanced_seams {m n} (p : Equiangular H m) (q : Equiangular G n) :
    D.eCount C = 2 * (C.val ∩ D.joints false).card ∧
    D.eCount C = 2 * (C.val ∩ D.joints true).card := by
  have cover : C.val ∩ D.marks ⊆ (C.val ∩ D.joints false) ∪ (C.val ∩ D.joints true) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    rcases D.mid_all ht hs b with ⟨s,h,rfl⟩|⟨s,h,rfl⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨a,(D.mid₁_mem h).2⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨a,(D.mid₂_mem h).2⟩)
  have sum : D.eCount C ≤ (C.val ∩ D.joints false).card + (C.val ∩ D.joints true).card :=
    (card_le_card cover).trans (card_union_le _ _)
  have l := D.joint_budget C false (D.left_turn p) nr
  have r := D.joint_budget C true (D.right_turn q) nl
  change (C.val ∩ D.hostSet false).card = 0 at nl
  change (C.val ∩ D.hostSet true).card = 0 at nr
  rw [nl,zero] at l
  rw [nr,zero] at r
  simp at l r
  have a : 2 * (C.val ∩ D.joints false).card ≤ D.eCount C := by
    exact_mod_cast l
  have b : 2 * (C.val ∩ D.joints true).card ≤ D.eCount C := by
    exact_mod_cast r
  omega

include ht hs in
theorem outside_mark (visible : D.Visible) (hit : ∀ C, D.hit C → D.disk C) :
    ∃ C, ¬D.disk C ∧ 0 < D.eCount C := by
  obtain ⟨v,t⟩ := visible
  obtain ⟨⟨i,b⟩,rfl⟩ := D.encode.surjective v
  let x := D.site (i,b)
  let C := D.cluster x
  change ¬D.disk C at t
  have p : x ∈ C.val := (D.cluster_iff _ _).mp rfl
  refine ⟨C,t,card_pos.mpr ⟨x,mem_inter.mpr ⟨p,?_⟩⟩⟩
  rcases D.rim_site ht hs i b with a|a|a
  · exact (t (hit C (Nat.add_pos_left
      (show 0 < D.r C from card_pos.mpr ⟨x,mem_inter.mpr ⟨p,a⟩⟩) _))).elim
  · exact (t (hit C (Nat.add_pos_right _
      (show 0 < D.sCount C from card_pos.mpr ⟨x,mem_inter.mpr ⟨p,a⟩⟩)))).elim
  exact a

end
end PolygonDissection.Research.RowGraph.Diagram
