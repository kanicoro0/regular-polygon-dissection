import PolygonDissection.Research.RowGraph.RimMeasures
import PolygonDissection.Research.RowGraph.SingleOwner

/-! # Open sides and original corners use disjoint boundary changes -/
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

/-- Index the host vertices in rim order using the actual exterior true edges. -/
structure RimIndex {m : ℕ} [NeZero m] (x : Fin m → Plane) where
  idx : Fin m ≃ Side w
  begin_at : ∀ i, w.edges.q (idx i).val = x i
  finish_at : ∀ i, w.edges.p (idx i).val = x (i+1)

variable {m : ℕ} [NeZero m] {x : Fin m → Plane} (E : RimIndex w x)
def openCuts := univ.filter (fun i => E.idx i ∈ splitSides w h)
def vertexCuts (x : Fin m → Plane) (H : Set Plane) (P : K → Set Plane) :=
  univ.filter (fun i => Joint H P (x i))

theorem open_iff (i) : i ∈ openCuts w h E ↔ E.idx i ∈ splitSides w h := by simp [openCuts]

omit [NeZero m] [Fintype K] in
theorem vertex_iff (i) : i ∈ vertexCuts x H P ↔ Joint H P (x i) := by simp [vertexCuts]

theorem open_count : (openCuts w h E).card = (splitSides w h).card := by
  apply card_bij (fun i _ => E.idx i)
  · exact fun i => (open_iff _ _ _ _).mp
  · exact fun _ _ _ _ e => E.idx.injective e
  intro s e
  obtain ⟨i,rfl⟩ := E.idx.surjective s
  exact ⟨i,(open_iff _ _ _ _).mpr e,rfl⟩

include B E
theorem rim_corner (i) : x i ∈ corners w := by
  rw [← E.begin_at i]
  exact B.extreme_corner w _ false

theorem rim_onto {p} (hp : p ∈ corners w) : ∃ i, x i = p := by
  obtain ⟨s,e⟩ := (B.cornerEnd w false).surjective ⟨p,hp⟩
  obtain ⟨i,rfl⟩ := E.idx.surjective s
  exact ⟨i,(E.begin_at i).symm.trans
    ((B.corner_end_eq w (E.idx i) false).symm.trans (congrArg Subtype.val e))⟩

theorem rim_inj : Function.Injective x := by
  intro i j e
  apply E.idx.injective
  apply B.extreme_unique w (b := false)
  exact (E.begin_at _).trans (e.trans (E.begin_at _).symm)

theorem cut_count :
    (openCuts w h E).card + (vertexCuts x H P).card ≤ {p | Joint H P p}.ncard := by
  let S := splitSides w h
  let C := vertexCuts x H P
  let L := S.image (seam w h)
  let R := C.image x
  have dis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p l r
    obtain ⟨s,u,rfl⟩ := mem_image.mp l
    obtain ⟨i,_,e⟩ := mem_image.mp r
    exact ((mem_marks w).mp (B.seam_mark w h u)).2.1 (e ▸ B.rim_corner w E i)
  have sub : (↑(L ∪ R) : Set Plane) ⊆ {p | Joint H P p} := by
    intro p hp
    rcases mem_union.mp hp with l|r
    · obtain ⟨s,u,rfl⟩ := mem_image.mp l
      exact B.seam_joint w h u
    obtain ⟨i,u,rfl⟩ := mem_image.mp r
    exact (vertex_iff i).mp u
  have f : {p | Joint H P p}.Finite :=
    w.vertices.finite_toSet.subset (fun p hp => B.joint_vertex w hp)
  have b := Set.ncard_le_ncard sub f
  have coe (A : Finset Plane) : (A : Set Plane).ncard = A.card := by simp
  rw [coe,card_union_of_disjoint dis] at b
  rw [open_count]
  unfold L R at b
  rw [card_image_iff.mpr (fun s ms t mt => B.seam_unique w h ms mt),
    Finset.card_image_of_injective _ (B.rim_inj w E)] at b
  exact b

theorem uncut {i} (u : i ∉ openCuts w h E) :
    ∃ k, trueEdge (P k) (x i) (x (i+1)) ∧ x i ∈ P k ∧ x (i+1) ∈ P k := by
  obtain ⟨k,_,e,l⟩ := B.complete_side w h (mt (open_iff w h E i).mpr u)
  rw [E.begin_at,E.finish_at] at e l
  exact ⟨k,e,l (left_mem_segment ..),l (right_mem_segment ..)⟩

theorem same_piece {i} (u : i ∉ vertexCuts x H P) {k j} (p : x i ∈ P k) (q : x i ∈ P j) :
    k = j := by
  by_contra ne
  exact u ((vertex_iff i).mpr ⟨((B.mem_corners w).mp (B.rim_corner w E i)).1,k,j,ne,p,q⟩)

omit B E

include B E in
/-- An uncut arc has a single owner, even if either endpoint is a joint. -/
theorem extend_arc {i} (u : i ∉ openCuts w h E) (c : i ∉ vertexCuts x H P)
    {k} (p : x i ∈ P k) : x (i+1) ∈ P k := by
  obtain ⟨j,_,q,r⟩ := B.uncut w h E u
  exact (B.same_piece w E c q p) ▸ r

def cut (S : Finset (Fin m)) (i : Fin m) : ℕ := if i ∈ S then 1 else 0

omit [NeZero m] in
theorem cut_pos {S : Finset (Fin m)} {i} (hi : i ∈ S) : 1 ≤ cut S i :=
  by rw [cut,if_pos hi]

theorem cut_sum (S : Finset (Fin m)) (j : Fin m) : ∑ i, cut S (i+j) = S.card := by
  have e := Equiv.sum_comp (Equiv.addRight j) (cut S)
  rw [show (∑ i, cut S i) = S.card by simp [cut,sum_boole]] at e
  exact e

/-- Count each open cut in all d+1 arcs containing its side, and
each corner cut only in the d arcs containing that corner internally. -/
theorem arc_count (S C : Finset (Fin m)) (d : ℕ)
    (meet : ∀ i, 1 ≤ cut S i + ∑ j ∈ range d,
      (cut S (i+(j:Fin m)+1) + cut C (i+(j:Fin m)+1))) :
    m ≤ S.card + d*(S.card+C.card) := by
  have tot := sum_le_sum (s := Finset.univ) (fun i _ => meet i)
  rw [sum_add_distrib, sum_comm] at tot
  have k : ∑ i, cut S i = S.card := by simpa using cut_sum S 0
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,k,
    add_assoc,sum_add_distrib,cut_sum,card_range] using tot

include B E in
theorem only_open (two : {p | Joint H P p}.ncard = 2)
    (d : ℕ) (size : m = 2*(d+1)) (hit : m ≤ (openCuts w h E).card +
      d*((openCuts w h E).card+(vertexCuts x H P).card)) :
    (openCuts w h E).card = 2 ∧ ∀ i, i ∉ vertexCuts x H P := by
  have n := B.cut_count w h E
  rw [two] at n
  have h := Nat.mul_le_mul_left d n
  refine ⟨by omega,fun i c => ?_⟩
  have l := card_pos.mpr ⟨i,c⟩
  omega

include B w in
theorem polygon_index {c b : ℂ} (nz : b ≠ 0) (size : 3 ≤ m)
    (next : ∀ i : Fin m, ProblemStatement.next i = i+1)
    (host : H = RegularHull.polygon c b m) :
    Nonempty (RimIndex w (RegularHull.vertex c b m)) := by
  subst H
  refine ⟨⟨B.sideNumber w nz size,B.side_q w nz size,?_⟩⟩
  intro i
  rw [B.side_p w nz size,next]

include B E in
theorem no_corner_joint (no : ∀ i, i ∉ vertexCuts x H P) (z : Plane) (j : Joint H P z) :
    z ∉ corners w := by
  intro m
  obtain ⟨i,rfl⟩ := B.rim_onto w E m
  exact no i ((vertex_iff i).mpr j)

end Tiling

end
end PolygonDissection.Research.RowGraph
