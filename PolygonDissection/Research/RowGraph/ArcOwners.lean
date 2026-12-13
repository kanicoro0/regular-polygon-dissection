import PolygonDissection.Research.RowGraph.HalfArcs

/-! # Opposite sides met by the two owners of the hexagonal rim -/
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

def Contact (R : Set Plane) (p q : Plane) :=
  ∃ u v : Plane, u ≠ v ∧ u ∈ R ∧ v ∈ R ∧ u ∈ segment ℝ p q ∧ v ∈ segment ℝ p q

include B h in
theorem occupy {s : Side w} (b : Bool) {i}
    (mem : extreme w s b ∈ P i) (off : ¬ Joint H P (extreme w s b)) :
    Contact (P i) (w.edges.q s.val) (w.edges.p s.val) := by
  let e := nearEnd w h s b
  have n : w.edges.owner e.val ≠ none := e.property.1
  obtain ⟨k,u⟩ := Option.ne_none_iff_exists'.mp n
  have sub := B.step_inside w u
  have a := sub (left_mem_segment ..)
  have d := sub (right_mem_segment ..)
  have p : extreme w s b ∈ P k := by
    rw [← outer_foot w h]
    cases b
    · exact a
    exact d
  have eq : i = k := by
    by_contra ne
    exact off ⟨((B.mem_corners w).mp (B.extreme_corner w s b)).1,i,k,ne,mem,p⟩
  have cov := B.step_covered w h (same_end w h s b)
  subst i
  exact ⟨_,_,(w.edges.edge e.val).1,a,d,cov (left_mem_segment ..),cov (right_mem_segment ..)⟩

end Tiling

end
end PolygonDissection.Research.RowGraph

namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (square a) hexagon P Q f) (pos : 0 < a) (eq : 2*a^2 = 3*Real.sqrt 3)
    (three : Fintype.card K = 3)
variable {k : K} {i j : Fin 6}

open Tiling EndpointGeometry Finset

def Across (R : Set Plane) (i : Fin 6) :=
  Contact R (V i) (V (i+1)) ∧ Contact R (V (i+3)) (V (i+3+1))

include D eq
variable (E : RimIndex D.s V) (two : (D.joints true).card = 2)
include E two
theorem two_cut_shape : ∃ i, openCuts D.s D.hs E = {i,i+3} := by
  obtain ⟨size,off⟩ := two_hex D eq E two
  obtain ⟨i,j,n,s⟩ := card_eq_two.mp size
  have cov (k : Fin 6) :
      k = i ∨ k = j ∨ k+1 = i ∨ k+1 = j ∨ k+2 = i ∨ k+2 = j := by
    have h := hex_meets D eq E k
    simp only [s,mem_insert,mem_singleton,off,false_or,or_false,or_assoc] at h
    exact h
  have t : j = i+3 := by
    have p := cov (i+1)
    have q := cov (i+3)
    have fact (i j : Fin 6)
        (p : i+1 = i ∨ i+1 = j ∨ i+1+1 = i ∨ i+1+1 = j ∨ i+1+2 = i ∨ i+1+2 = j)
        (q : i+3 = i ∨ i+3 = j ∨ i+3+1 = i ∨ i+3+1 = j ∨ i+3+2 = i ∨ i+3+2 = j) :
        j = i+3 := by
      simp only [Fin.ext_iff,Fin.val_add,show (1:Fin 6).val = 1 by rfl,
        show (2:Fin 6).val = 2 by rfl,show (3:Fin 6).val = 3 by rfl] at p q ⊢
      omega
    exact fact i j p q
  exact ⟨i,by rw [s,t]⟩

theorem begin_contact (h : V i ∈ Q k) : Contact (Q k) (V i) (V (i+1)) := by
  have u : extreme D.s (E.idx i) false = V i := E.begin_at i
  have off := mt (vertex_iff i).mpr ((two_hex D eq E two).2 i)
  have b := D.right.occupy D.s D.hs (s := E.idx i) false (i := k)
    (by rwa [u]) (by rwa [u])
  rwa [E.begin_at,E.finish_at] at b

theorem finish_contact (h : V (i+1) ∈ Q k) : Contact (Q k) (V i) (V (i+1)) := by
  have u : extreme D.s (E.idx i) true = V (i+1) := E.finish_at i
  have off := mt (vertex_iff (i+1)).mpr ((two_hex D eq E two).2 (i+1))
  have b := D.right.occupy D.s D.hs (s := E.idx i) true (i := k)
    (by rwa [u]) (by rwa [u])
  rwa [E.begin_at,E.finish_at] at b

theorem spans (e : openCuts D.s D.hs E = {i,i+3}) :
    ∃ k, Across (Q k) i ∧ V (i+1) ∈ Q k ∧ V (i+2) ∈ Q k ∧ V (i+3) ∈ Q k := by
  have g : i+1 ∉ openCuts D.s D.hs E ∧ i+2 ∉ openCuts D.s D.hs E := by
    rw [e]
    exact (show ∀ p : Fin 6, p+1 ∉ ({p,p+3} : Finset (Fin 6)) ∧
      p+2 ∉ ({p,p+3} : Finset (Fin 6)) by decide) i
  obtain ⟨k,_,p,q⟩ := D.right.uncut _ _ E g.1
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at q
  have r := D.right.extend_arc _ _ E g.2 ((two_hex D eq E two).2 _) q
  rw [add_assoc,show (2:Fin 6)+1 = 3 by decide] at r
  exact ⟨k,⟨finish_contact D eq E two p,begin_contact D eq E two r⟩,p,q,r⟩

theorem opposite_contacts : ∃ i : Fin 6, 1 < (univ.filter (fun k => Across (Q k) i)).card := by
  obtain ⟨i,e⟩ := two_cut_shape D eq E two
  obtain ⟨k,b,x,y,z⟩ := spans D eq E two e
  have a : i+3+3 = i := (show ∀ i : Fin 6, i+3+3 = i by decide) i
  obtain ⟨j,c,_,_,w⟩ := spans D eq E two (i := i+3) (by rw [a,e,pair_comm])
  rw [a] at w
  unfold Across at c
  rw [a] at c
  refine ⟨i,one_lt_card_iff.mpr ⟨k,j,mem_filter.mpr ⟨mem_univ _,b⟩,
    mem_filter.mpr ⟨mem_univ _,c.symm⟩,?_⟩⟩
  rintro rfl
  exact four D eq w x y z

omit E in
include pos three in
theorem shared (left : (D.joints false).card = 2) :
    ∃ i k, Base a (P k) ∧ Across (Q k) i := by
  obtain ⟨E⟩ := hexagon_index D
  obtain ⟨i,b⟩ := opposite_contacts D eq E two
  obtain ⟨F⟩ := square_index D pos
  have low := square_starts D eq F
  rw [(two_square D eq F left).1] at low
  let S := univ.filter (fun k => Base a (P k))
  let H := univ.filter (fun k => Across (Q k) i)
  have sum := card_union_add_card_inter S H
  have n := card_le_univ (S ∪ H)
  change 1 < H.card at b
  change 4 ≤ 2 + S.card at low
  obtain ⟨k,h⟩ := card_pos.mp (show 0 < (S ∩ H).card by omega)
  exact ⟨i,k,(mem_filter.mp (mem_inter.mp h).1).2,(mem_filter.mp (mem_inter.mp h).2).2⟩

end
end PolygonDissection.Research.RowGraph.SquareHex
