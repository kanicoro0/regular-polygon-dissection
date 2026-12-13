import PolygonDissection.Research.RowGraph.Rim
import PolygonDissection.Research.EndpointGeometry.TwoShores

/-! # Delete paired edges and close each rim row across its own missing side

The artificial link below belongs to the *row*, not to the
physical corner. In particular it generally joins distinct points.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section


variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
local notation "σ" => follow w h
open Equiv.Perm

/-- A free true edge, keeping the original owner and direction. -/
abbrev Loose := {i : X // ¬ Exterior w (i,true) ∧ ¬ Exact w (i,true)}

local notation "F" => Loose w

def looseFlag (x : F) (b : Bool) : Free w := ⟨(x.val,b),x.property⟩

def looseFlags : F × Bool ≃ Free w where
  toFun x := looseFlag w x.1 x.2
  invFun x := (⟨x.val.1,x.property⟩,x.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def looseEdges : F ≃ {i : Piece w // Unpaired w i} where
  toFun x := ⟨realEdge w x.property.1,fun ⟨y,r⟩ =>
    x.property.2 ⟨x.property.1,y.val,real_ne w y,r⟩⟩
  invFun x := ⟨x.val.val,real_ne w x.val,fun ⟨_,_,ne,r⟩ =>
    x.property ⟨realEdge w ne,r⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Missing (x : F) := w.edges.owner (σ x.val) = none

theorem exact_step (x : X) : Exact w (σ x,true) ↔ Exact w (x,true) :=
  exact_iff w h (x,true)

theorem free_along {x y : X} (s : (σ).SameCycle x y) (hx : ¬Exact w (x,true)) :
    ¬ Exact w (y,true) :=
  along_cycle s (P := fun z => ¬ Exact w (z,true)) hx
    (fun i _ n a => n ((exact_step w h i).mp a))

def skip (x : F) : F :=
  if e : Missing w h x then
    ⟨σ (σ x.val),fun k => follow_owner w h _ (k.trans (Eq.symm e)),
      fun z => x.property.2 ((exact_step w h _).mp ((exact_step w h _).mp z))⟩
  else ⟨σ x.val,e,fun z => x.property.2 ((exact_step w h _).mp z)⟩

theorem skip_val (x : F) :
    (skip w h x).val = if Missing w h x then σ (σ x.val) else σ x.val := by
  unfold skip; split <;> rfl

theorem skip_injective : Function.Injective (skip w h) := by
  intro x y eq
  replace eq := congrArg Subtype.val eq
  rw [skip_val,skip_val] at eq
  apply Subtype.ext
  split_ifs at eq with a b b
  · exact (σ).injective ((σ).injective eq)
  · exact (y.property.1 (by rw [Exterior]; change w.edges.owner y.val = none
                            rw [← (σ).injective eq]; exact a)).elim
  · exact (x.property.1 (by rw [Exterior]; change w.edges.owner x.val = none
                            rw [(σ).injective eq]; exact b)).elim
  exact (σ).injective eq

def roll : Equiv.Perm F :=
  Equiv.ofBijective (skip w h) (Finite.injective_iff_bijective.mp (skip_injective w h))

local notation "Δ" => roll w h

theorem roll_val (x : F) :
    (Δ x).val = if Missing w h x then σ (σ x.val) else σ x.val := skip_val w h x

theorem roll_same (x : F) : (σ).SameCycle x.val (Δ x).val := by
  rw [roll_val]; split <;> simp only [sameCycle_apply_right, SameCycle.rfl]

theorem roll_cycle (x y : F) : (Δ).SameCycle x y ↔ (σ).SameCycle x.val y.val := by
  constructor
  · intro s
    exact along_cycle s (P := fun z => (σ).SameCycle x.val z.val) .rfl
      fun i _ hi => hi.trans (roll_same w h i)
  intro s
  let P (i : X) := ∀ z : F, z.val = i → (Δ).SameCycle x z
  have E : ∀ i, (σ).SameCycle x.val i → P i ∧ (w.edges.owner i = none → P (σ i)) := by
    intro i si
    apply along_cycle si
    · exact ⟨fun z e => (Subtype.ext e : z = x).symm ▸ SameCycle.rfl,
        fun ext => (x.property.1 ext).elim⟩
    intro j sj ih
    by_cases hj : w.edges.owner j = none
    · exact ⟨ih.2 hj,fun e => (follow_owner w h j (e.trans hj.symm)).elim⟩
    let z : F := ⟨j,hj,free_along w h sj x.property.2⟩
    have zz : (Δ).SameCycle x (Δ z) := sameCycle_apply_right.mpr (ih.1 z rfl)
    constructor
    · intro t et
      have n : ¬ Missing w h z := fun e => t.property.1
        (show w.edges.owner t.val = none from et.symm ▸ (show w.edges.owner (σ j) = none from e))
      have a : Δ z = t := Subtype.ext ((roll_val w h z).trans ((if_neg n).trans et.symm))
      exact a ▸ zz
    · intro e t et
      have a : Δ z = t := Subtype.ext ((roll_val w h z).trans
        ((if_pos (show Missing w h z from e)).trans et.symm))
      exact a ▸ zz
  exact (E y.val s).1 y rfl

/-- Exterior true edges, one per intrinsic side of the host. -/
abbrev Side := {i : X // w.edges.owner i = none}

theorem no_exact_exterior {e : X} (he : w.edges.owner e = none) :
    ¬ Exact w (e,true) := fun p => p.1 he

def gap : Side w ↪ F where
  toFun e := ⟨(σ).symm e.val,
    fun a => follow_owner w h ((σ).symm e.val) ((by
      rw [Equiv.apply_symm_apply]; exact e.property : w.edges.owner (σ ((σ).symm e.val)) = none).trans
        (Eq.symm a)),
    fun t => no_exact_exterior w e.property
      ((σ).apply_symm_apply e.val ▸ (exact_step w h _).mpr t)⟩
  inj' _ _ a := Subtype.ext ((σ).symm.injective (congrArg Subtype.val a))

theorem gap_follow (e : Side w) : σ (gap w h e).val = e.val := (σ).apply_symm_apply e.val

theorem missing_gap (e : Side w) : Missing w h (gap w h e) := by
  rw [Missing,gap_follow]; exact e.property

theorem range_gap (x : F) : x ∈ range (gap w h) ↔ Missing w h x := by
  refine ⟨?_,fun e => ⟨⟨σ x.val,e⟩,Subtype.ext ((σ).symm_apply_apply x.val)⟩⟩
  rintro ⟨e,rfl⟩
  exact missing_gap w h _

theorem roll_gap (e : Side w) : (Δ (gap w h e)).val = σ e.val := by
  rw [roll_val,if_pos (missing_gap w h e),gap_follow]

theorem roll_join {x : F} (nx : ¬Missing w h x) :
    (Δ x).val = σ x.val := by rw [roll_val,if_neg nx]

theorem join_fixed (x : F) :
    localJoin w h (looseFlag w x true) = looseFlag w x true ↔ Missing w h x :=
  fixed_iff w h _

theorem join_fixed_other (x : F) :
    localJoin w h (looseFlag w (Δ x) false) = looseFlag w (Δ x) false ↔ Missing w h x := by
  rw [fixed_iff]
  change w.edges.owner ((σ).symm (Δ x).val) = none ↔ _
  by_cases a : Missing w h x
  · rw [roll_val,if_pos a,Equiv.symm_apply_apply]
    exact .rfl
  · rw [roll_join w h a,Equiv.symm_apply_apply]
    exact iff_of_false x.property.1 a

theorem join_roll {x : F} (nx : ¬Missing w h x) :
    localJoin w h (looseFlag w x true) = looseFlag w (Δ x) false := by
  apply Subtype.ext
  rw [localJoin,dif_neg (show ¬ Exterior w (fullJoin w h (looseFlag w x true).val) from nx)]
  exact Prod.ext (roll_join w h nx).symm rfl

theorem gap_reset (e : Side w) : w.edges.q (gap w h e).val = w.edges.p e.val ∧
    w.edges.p (Δ (gap w h e)).val = w.edges.q e.val := by
  rw [← follow_point w h,gap_follow,roll_gap,follow_point]; exact ⟨rfl,rfl⟩

/-- The two ends of a missing link are distinct. -/
theorem continuous_iff (x : F) :
    w.edges.q x.val = w.edges.p (Δ x).val ↔ ¬Missing w h x := by
  refine ⟨fun eq a => ?_, fun n => by rw [roll_join w h n,follow_point]⟩
  obtain ⟨e,rfl⟩ := (range_gap w h x).mpr a
  rw [(gap_reset w h e).1,(gap_reset w h e).2] at eq
  exact (w.edges.edge e.val).1 eq

end
end PolygonDissection.Research.RowGraph
