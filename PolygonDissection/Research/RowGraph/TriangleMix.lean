import PolygonDissection.Research.RowGraph.TriangleAccount
import PolygonDissection.Research.RowGraph.DoubleCross
import PolygonDissection.Research.RowGraph.TreeCaps
import PolygonDissection.Research.RowGraph.RimVisits

/-! # How the two shores must communicate -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))


variable (a : Equiangular H 4) (b : Equiangular G 3) (three : Fintype.card K = 3)
    {U : D.Cluster} (tri : D.sCount U = 3)

local notation "R" => Side D.s
local notation "V" => D.branches U
variable (split : ∀ s : Side D.s, s ∈ splitSides D.s D.hs)

include split

theorem split_right : (N).AllSplit true := by
  intro i g k
  have hd : (N).join (i,true) = (i,true) := ((N).join_eq _).mpr g
  obtain ⟨s,h⟩ := D.port_rep p hd k
  have e : (N).next i = .inr (nearEnd D.s D.hs s false) := by
    rw [← show (D.rightPort s true).1 = i from congrArg Prod.fst h,D.wire_track]
    rfl
  rw [e,D.mark_right,start_end]
  exact (mem_links _ _).mp (D.right.first_links _ _ (mem_image_of_mem _ (split s)))

omit split in
/-- On separated rows, each vertex tree requiring a straight mark
on a shore with no corners of its own uses a different mark from
the first cut of any side of that shore. -/
theorem off_rim_cost (sep : (N).Separated) (S : Finset D.Cluster)
    (need : ∀ C ∈ S, D.disk C ∧ D.sCount C = 0 ∧
      ∃ x ∈ C.val, x ∈ D.marks ∧ D.side x = true) :
    S.card + (splitSides D.s D.hs).card ≤ (Tiling.marks D.s).card := by
  have get (C : ↥S) : ∃ i : Loose D.s,
      i.val ∈ leftover D.s D.hs ∧ D.cluster (D.site (.inr i,true)) = C.val := by
    obtain ⟨tr,n,x,m,a,k⟩ := need _ C.property
    obtain ⟨i,⟨h,rfl⟩,_⟩ := D.single_mark p _ a
    cases i with
    | inl i => exact Bool.noConfusion k
    | inr i =>
      refine ⟨i,mem_sdiff.mpr ⟨(mem_links _ _).mpr ((D.mark_right p i).mp h),?_⟩,
        (D.cluster_iff _ _).mpr m⟩
      intro hit
      obtain ⟨s,_,e⟩ := mem_image.mp hit
      have id : nearEnd D.s D.hs s false = i := Subtype.ext ((start_end _ _ _).trans e)
      subst i
      have tag := (D.tag_eq p _ _).mpr m
      apply Nat.ne_of_gt ((D.tree_shore p sep tr tag true).mp _) n
      change ((N).part ((N).block (D.rightPort s false).1)).Meets true
      rw [D.port_block]
      exact D.block_meets p _
  choose i hi f using get
  have le := Fintype.card_le_of_injective
    (fun C : ↥S => (⟨(i C).val,hi C⟩ : ↥(leftover D.s D.hs))) (by
      intro A B e
      apply Subtype.ext
      have t := congrArg Subtype.val e
      rw [← f A,← f B,show i A = i B from Subtype.ext t])
  rw [Fintype.card_coe,Fintype.card_coe] at le
  exact (Nat.add_le_add_right le _).trans_eq (D.right.leftover_count D.s D.hs)

include a b tri three in
theorem separated_branch (sep : (N).Separated) : (V).card ≤ 1 := by
  have c := D.off_rim_cost p sep V (fun C h => by
    obtain ⟨ne,tr⟩ := D.in_branches.mp h
    exact ⟨tr,D.off_triangle b tri ne,(D.branch_pair p a b three tri h).2.2⟩)
  rw [eq_univ_of_forall split,card_univ,← Nat.card_eq_fintype_card,
    D.right.side_count,← D.right_count,D.right_size b] at c
  have e := D.right.mark_bound D.s D.count₂
  omega

omit split

include b tri in
theorem triangle_crossings : (N).crossings ≤ D.r U ∧
    ((N).crossings = D.r U →
      ∀ c, 0 < ((N).record c).visits false → (D.tag p c = U ↔ ((N).record c).Mixed)) := by
  have e : D.crossing p U = (N).tally WalkData.crosses := by
    rw [← D.sum_clusters]
    exact (sum_eq_single_of_mem U (mem_univ _) (fun C _ ne =>
      Nat.eq_zero_of_not_pos fun h =>
        Nat.ne_of_gt (D.cross_corners p h).2 (D.off_triangle b tri ne))).symm
  have t : (N).tally WalkData.crosses = 2 * (N).crossings :=
    (D.sum_clusters p WalkData.crosses).symm.trans (D.mixed_cross p)
  obtain ⟨le,eq⟩ := (N).crossing_fibre (D.tag p) U e
  have f : fibre (D.tag p) (fun c => ((N).record c).visits false) U = 2 * D.r U :=
    D.site_visits p U false
  exact ⟨by omega,fun h => eq (by omega)⟩

include split
variable {α : ℝ} (o : (D.wiring p).Ordered α) (tight : (D.wiring p).TightRight)
include o tight

theorem left_mark {C} {x : D.V} (mem : x ∈ C.val) (m : x ∈ D.marks) (k : D.side x = false) :
    ∃ c, D.tag p c = C ∧ (N).district c ∈ (N).leftBlocks := by
  obtain ⟨i,⟨_,rfl⟩,_⟩ := D.single_mark p _ m
  refine ⟨(N).cut.cls (i,true),(D.tag_eq p _ _).mpr mem,?_⟩
  change (N).block i ∈ _
  by_contra n
  have h := (N).in_right.mpr (mt (N).in_left.mpr n)
  have t := ((N).right_end o (D.split_right p split) tight h).1
  exact Bool.noConfusion (t.symm.trans (((D.wire_kind p (i,true))).trans k))

include b tri in
theorem triangle_mixes (tr : D.disk U) : ¬(N).Separated := by
  intro sep
  have r : D.r U = 0 := Nat.eq_zero_of_not_pos fun h =>
    D.no_mixed_tree p sep (C := U) ⟨h,by omega⟩ tr
  obtain ⟨x,m,h,k⟩ := D.opposite_mark U true (D.right_turn b) r (by
    change (U.val ∩ D.hostSet true).card = 3 at tri
    unfold disk at tr
    rw [tri,tr]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) (D.eCount U))])
  obtain ⟨c,e,t⟩ := D.left_mark p split o tight (C := U) m h k
  exact Nat.ne_of_gt ((D.tree_shore p sep tr e false).mp ((N).in_left.mp t)) r

/-- A missed component supporting a closed circuit over the second
rim must have a straight mark there. An Euler characteristic of zero
forces a first-shore mark on that very component. -/
theorem left_loop {j} (t : Equiangular G j) (vis : D.Visible)
    (empty : ∀ C, ¬D.disk C → D.r C = 0 ∧ D.sCount C = 0 ∧ chi D.source C.val = 0) :
    0 < (N).leftReserve := by
  obtain ⟨c,nd⟩ := D.visible_class p vis
  obtain ⟨⟨i,u⟩,rfl⟩ := (N).cut.cls_onto c
  let C := D.tag p ((N).cut.cls (i,u))
  obtain ⟨r,s,z⟩ := empty C nd
  have cl := D.no_corners_closed p _ r s
  by_cases m : (N).block i ∈ (N).leftBlocks
  · exact (N).loop_district cl m
  have n := (N).in_right.mpr (mt (N).in_left.mpr m)
  have ne := ((N).is_closed _).mp cl (i,u) rfl
  have h := ((N).right_end o (D.split_right p split) tight n).2.2 u ne
  have mark : D.site (i,u) ∈ D.marks := by
    cases u
    · rw [← D.site_join p (i,false),Track.join,if_neg (mt ((N).join_eq _).mpr ne)]
      exact D.actual_mark p _ h
    exact D.actual_mark p _ h
  have pos : 0 < D.eCount C :=
    card_pos.mpr ⟨_,mem_inter.mpr ⟨(D.tag_eq p _ _).mp rfl,mark⟩⟩
  obtain ⟨x,hx,k,l⟩ := D.opposite_mark C true (D.right_turn t) r (by
    change (C.val ∩ D.hostSet true).card = 0 at s
    rw [s,z]
    simp [pos])
  obtain ⟨d,e,v⟩ := D.left_mark p split o tight (C := C) hx k l
  exact (N).loop_district (D.no_corners_closed p d (e.symm ▸ r) (e.symm ▸ s)) v

end
end PolygonDissection.Research.RowGraph.Diagram
