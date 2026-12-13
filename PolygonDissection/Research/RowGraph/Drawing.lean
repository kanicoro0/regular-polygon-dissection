import PolygonDissection.Research.RowGraph.Regular
import PolygonDissection.Research.RowGraph.Subtrack

/-! # Reading a shore in units of the first host's side length -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open Equiv.Perm
namespace Charts
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable {w : Raw (withExterior H P)} {h : RayUnique w} (A : Charts w h)
local notation "F" => Loose w
local notation "σ" => follow w h
local notation "Δ" => roll w h
variable {L : ℝ} {k : Bool}

def draw (L : ℝ) (k : Bool) : Track F where
  next := Δ
  l i := A.pos i.val / L
  r i := A.pos (σ i.val) / L
  kind _ := k

local notation "T" => A.draw L k
variable (p : 0 < L)
include p

theorem step_size (i : F) : (T).l i ≠ (T).r i :=
  fun e => A.steps_ne i.val ((div_left_inj' p.ne').mp e)

theorem drawn_length (i : F) : (T).len i =
    Real.sqrt (sqDist (w.edges.p i.val) (w.edges.q i.val)) / L := by
  change |_ / L - _ / L| = _
  rw [← sub_div,abs_div,abs_of_pos p,A.size]

theorem gap_iff (i : F) : (T).gap i ↔ Missing w h i := by
  change A.pos (σ i.val) / L ≠ A.pos (Δ i).val / L ↔ _
  rw [Ne,div_left_inj' p.ne',roll_val]
  split
  · exact iff_of_true (A.steps_ne _) ‹_›
  exact iff_of_false (fun e => e rfl) ‹_›

theorem neg_iff (i : F) : (T).neg i = 0 ↔ Up (σ) A.pos i.val := by
  change (if A.pos (σ i.val) / L < A.pos i.val / L then (1 : Bit) else 0) = 0 ↔ _
  simp only [div_lt_div_iff_of_pos_right p]
  rcases lt_or_gt_of_ne (A.steps_ne i.val) with u|d
  · rw [if_neg (not_lt.mpr u.le)]; exact iff_of_true rfl u
  rw [if_pos d]
  exact iff_of_false one_ne_zero (not_lt.mpr d.le)

theorem turns {i : F} (hi : ¬Missing w h i) :
    (T).neg i ≠ (T).neg ((T).next i) ↔ Fold w h i.val := by
  rw [A.fold_iff,← roll_join w h hi,← A.neg_iff (k := k) p,← A.neg_iff (k := k) p]
  change (T).neg i ≠ (T).neg (Δ i) ↔ _
  have a (j : F) : (T).neg j = 1 ∨ (T).neg j = 0 := by unfold Track.neg; split <;> simp
  rcases a i with e|e <;> rcases a (Δ i) with d|d <;> simp [e,d]

variable (B : Tiling H P)
include B

theorem mark_iff (i : F) : (T).mark i ↔ ¬Fold w h i.val := by
  rw [Track.mark,A.gap_iff p]
  constructor
  · exact fun a e => (A.turns (k := k) p a.2).mpr e a.1
  intro e
  obtain ⟨j,a,n⟩ := B.mark_real w h e
  have no : ¬ Missing w h i := (Subtype.ext a : j = i) ▸ n
  exact ⟨not_ne_iff.mp (mt (A.turns p no).mp e),no⟩

theorem ordered {α d : ℝ} (host : Equilateral H d)
    (scale : d / L = if k then α else 1) : (T).Ordered α where
  size := A.step_size p
  shore _ := rfl
  reset i hi := by
    obtain ⟨e,rfl⟩ := (range_gap w h i).mpr ((A.gap_iff (k := k) p _).mp hi)
    change A.pos _ / L - A.pos (Δ (gap w h e)).val / L = if k then α else 1
    rw [← sub_div,B.gap_length w h A,host.length _ _ (B.true_side w e.property),scale]
  rim i hi j sj := by
    obtain ⟨e,rfl⟩ := (range_gap w h i).mpr ((A.gap_iff (k := k) p _).mp hi)
    constructor
    · have ri := (B.has_gap w h _).mpr ⟨e,sj.symm⟩
      exact (A.neg_iff p _).mpr ((B.rim_bank w h A ri).mpr j.property.1)
    intro hj
    obtain ⟨e',rfl⟩ := (range_gap w h j).mpr ((A.gap_iff (k := k) p _).mp hj)
    exact congrArg (gap w h) (B.side_unique w h sj).symm
  folds i hi := by
    have n : ¬ Tiling.Rim w i.val := by
      intro r
      obtain ⟨e,he⟩ := (B.has_gap w h i).mp r
      exact hi _ he ((A.gap_iff p _).mpr (missing_gap w h e))
    obtain ⟨x,y,sx,sy,ne,f⟩ := B.internal_turns w h n
    obtain ⟨z,sz,m⟩ := B.internal_mark w h n
    refine ⟨x,y,sx,sy,ne,?_,z,sz,(A.mark_iff p B z).mpr m⟩
    intro j sj
    exact (A.turns p (mt (A.gap_iff p j).mpr (hi _ sj))).trans (f j sj)
omit B in
theorem join (d : F × Bool) :
    looseFlags w ((T).join d) = localJoin w h (looseFlags w d) := by
  suffices ∀ i b, looseFlags w ((T).join ((T).port i b)) =
      localJoin w h (looseFlags w ((T).port i b)) from
    (T).port_at d ▸ this ((T).node d) d.2
  intro i b
  rw [Track.join_port]
  split
  · rename_i c
    have a := (A.gap_iff p i).mp c
    cases b
    · exact ((join_fixed_other w h i).mpr a).symm
    exact ((join_fixed w h i).mpr a).symm
  rename_i c
  have a := join_roll w h (mt (A.gap_iff p i).mpr c)
  cases b
  · exact (join_twice w h).eq_iff.mp a
  exact a.symm

end Charts

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

abbrev Intervals := Loose D.t ⊕ Loose D.s
def axes₁ := Classical.choice (charts_exist D.t D.ht)
def axes₂ := Classical.choice (charts_exist D.s D.hs)

def tracks (L : ℝ) : Track D.Intervals :=
  (D.axes₁.draw L false).sum (D.axes₂.draw L true)

variable {L M : ℝ}

theorem tracks_ordered (P₁ : Equilateral H L) (Q₁ : Equilateral G M) :
    (D.tracks L).Ordered (M/L) :=
  Track.ordered_sum
    (D.axes₁.ordered P₁.pos D.left P₁ (div_self P₁.pos.ne'))
    (D.axes₂.ordered P₁.pos D.right Q₁ rfl)

end Diagram

end
end PolygonDissection.Research.RowGraph
