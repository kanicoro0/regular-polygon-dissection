import PolygonDissection.Research.RowGraph.TriangleTurn
import PolygonDissection.Research.RowGraph.TriangleEquality

/-! # The crossing block cannot close up on two corners -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

variable (a : Equiangular H 4) (b : Equiangular G 3)
    {U : D.Cluster} (tri : D.sCount U = 3)

variable (split : ∀ s : Side D.s, s ∈ splitSides D.s D.hs)

variable {α : ℝ} (o : (D.wiring p).Ordered α) (bounds : ∀ b, ((D.wiring p).part b).Bounds)

local notation "S" => Side D.t
local notation "I" => nearEnd D.t D.ht
/-- A nonempty set of corners closed under exterior succession
contains the entire rim, for any simple host. -/
theorem full_rim {C : D.Cluster} (pos : 0 < D.r C)
    (closed : ∀ s : S, D.cluster (D.end₁ s true) = C → D.cluster (D.end₁ s false) = C) :
    D.r C = D.leftSet.card := by
  obtain ⟨x,m⟩ := card_pos.mp pos
  obtain ⟨s,rfl⟩ := D.end₁_all (mem_inter.mp m).2 true
  suffices D.leftSet ⊆ C.val by rw [r,inter_eq_right.mpr this]
  intro y hy
  obtain ⟨t,rfl⟩ := D.end₁_all hy true
  apply (D.cluster_iff _ _).mp
  refine face_induction D.t none (p := fun u => D.cluster (D.end₁ u true) = C)
    ?_ (s := s) ((D.cluster_iff _ _).mpr (mem_inter.mp m).1) t
  intro u h
  rw [D.end₁_step,closed u h]

/-- The two ports of a side always belong to the same row block.
If every first-shore endpoint of one vertex component lies in one
block and conversely, this forces closure under the rim successor. -/
theorem closed_rim {C : D.Cluster} {B : (N).Block}
    (h : ∀ c, 0 < ((N).record c).visits false → (D.tag p c = C ↔ (N).district c = B)) :
    ∀ s : S, D.cluster (D.end₁ s true) = C → D.cluster (D.end₁ s false) = C := by
  intro s
  let i (k) : D.Intervals := .inl (I s k)
  have t (k) : D.cluster (D.end₁ s k) = C ↔ (N).block (i k) = B := by
    apply h ((N).cut.cls (i k,k))
    refine ((N).visit_iff _ _).mpr ⟨_,rfl,?_,by rw [D.wire_kind]; rfl⟩
    apply (D.fix₁ _ _ _).mpr
    cases k
    · exact (join_fixed_other _ _ _).mpr (missing_gap _ _ s)
    exact (join_fixed _ _ _).mpr (missing_gap _ _ s)
  have step : (N).next (i true) = i false := by rw [D.wire_track]; rfl
  rw [t,t,← step,Wiring.block_next]
  exact id

include a b tri split o bounds

/-- The budgets and parity force at least one passage between
exposed triangle intervals in the same order. -/
theorem same_order (irr : Irrational α) (E : D.TriangleEquality p U) : (N).SameOrder true := by
  by_contra no
  have sp := D.split_right p split
  have size := D.triangle_sides p b
  obtain ⟨B,m,t,rest⟩ := (N).right_singleton o sp bounds E.right E.mix size E.odd no
  obtain ⟨u,e,_⟩ := D.one_right p t
  have one := D.path_right p (s := u) (by rw [e,t]) (by rw [e];exact (N).in_right.mp m)
  have ret := D.triangle_returns p b tri E.tree one no
  have l := (N).return_cost bounds o irr ret E.paid
  have erase : (N).leftBlocks = univ.erase B := by
    ext j
    rw [mem_erase,and_iff_left (mem_univ _)]
    exact ⟨fun z q => (N).in_right.mp m ((N).in_left.mp (q ▸ z)),rest j⟩
  have q := sum_erase_add _ (fun j => ((N).part j).sides true) (mem_univ B)
  dsimp only at q
  rw [← erase,t,(N).sum_sides bounds,size] at q
  obtain ⟨x,closed⟩ := D.triangle_crossings p b tri
  have u' := (D.triangle_cluster a b).2 U
  have price := E.price
  have eq : (N).crossings = 2 := by omega
  have r : D.r U = 2 := by omega
  have s := E.returns
  have c := E.circuits
  obtain ⟨j,hj⟩ := (N).double_cross bounds o irr ret E.paid eq c (by omega)
  have h := D.closed_rim p (C := U) (B := j) (fun i v =>
    (closed (eq.trans r.symm) i v).trans (hj i v).symm)
  have := (D.full_rim (by omega : 0 < D.r U) h).trans (D.left_size a)
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
