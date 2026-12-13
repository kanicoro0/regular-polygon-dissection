import PolygonDissection.Research.RowGraph.Roll

/-! # Internal rows on the free edges alone -/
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
local notation "F" => Loose w
local notation "Δ" => roll w h

include B

theorem side_unique {e f : Side w} (s : (Δ).SameCycle (gap w h e) (gap w h f)) :
    e = f := by
  have a := (roll_cycle w h _ _).mp s
  apply Subtype.ext
  apply B.exterior_unique w h _ e.property f.property
  rw [← gap_follow w h e,← gap_follow w h f]
  exact sameCycle_apply_left.mpr (sameCycle_apply_right.mpr a)

theorem has_gap (x : F) :
    Rim w x.val ↔ ∃ e, (Δ).SameCycle x (gap w h e) := by
  rw [B.rim_cycle w h]
  constructor
  · rintro ⟨e,he,ext⟩
    exact ⟨⟨e,ext⟩,(roll_cycle w h _ _).mpr (sameCycle_inv_apply_right.mpr he)⟩
  rintro ⟨e,he⟩
  exact ⟨e.val,sameCycle_inv_apply_right.mp ((roll_cycle w h _ _).mp he),e.property⟩

theorem internal_step {x : F} (inside : ¬Rim w x.val) :
    ¬ Missing w h x := fun n =>
  inside ((B.rim_cycle w h).mpr ⟨_,sameCycle_apply_right.mpr .rfl,n⟩)

theorem internal_lift {x : F} (inside : ¬Rim w x.val) {j : X}
    (s : (σ).SameCycle x.val j) : ∃ z : F, z.val = j :=
  ⟨⟨j,fun e => inside ((B.rim_cycle w h).mpr ⟨j,s,e⟩),
    free_along w h s x.property.2⟩,rfl⟩

/-- Two actual turns, not counting any other physical event at the
same point. -/
theorem internal_turns {x : F} (inside : ¬Rim w x.val) :
    ∃ i j : F, (Δ).SameCycle x i ∧ (Δ).SameCycle x j ∧ i ≠ j ∧
      ∀ k : F, (Δ).SameCycle x k → (Fold w h k.val ↔ k = i ∨ k = j) := by
  obtain ⟨A⟩ := charts_exist w h
  obtain ⟨u,v,su,sv,ne,_,_,both⟩ := A.order x.val
  obtain ⟨i,rfl⟩ := B.internal_lift w h inside su
  obtain ⟨j,rfl⟩ := B.internal_lift w h inside sv
  refine ⟨i,j,(roll_cycle w h _ _).mpr su,(roll_cycle w h _ _).mpr sv,
    fun e => ne (congrArg Subtype.val e),fun k sk => ?_⟩
  rw [both k.val ((roll_cycle w h _ _).mp sk),Subtype.val_inj,Subtype.val_inj]

theorem internal_mark {x : F} (inside : ¬Rim w x.val) :
    ∃ y : F, (Δ).SameCycle x y ∧ ¬ Fold w h y.val := by
  obtain ⟨i,j,si,sj,ij,both⟩ := B.internal_turns w h inside
  have ni := B.internal_step w h (mt (B.rim_same w h ((roll_cycle w h _ _).mp si)).mpr inside)
  have nj := B.internal_step w h (mt (B.rim_same w h ((roll_cycle w h _ _).mp sj)).mpr inside)
  have di := roll_join w h ni
  have dj := roll_join w h nj
  by_contra! no
  have ii : Δ i = j :=
    ((both _ (sameCycle_apply_right.mpr si)).mp (no _ (sameCycle_apply_right.mpr si))).resolve_left
      (fun a => follow_owner w h _ (congrArg w.edges.owner (di.symm.trans (congrArg Subtype.val a))))
  have jj : Δ j = i :=
    ((both _ (sameCycle_apply_right.mpr sj)).mp (no _ (sameCycle_apply_right.mpr sj))).resolve_right
      (fun a => follow_owner w h _ (congrArg w.edges.owner (dj.symm.trans (congrArg Subtype.val a))))
  exact i.property.2 ⟨i.property.1,σ i.val,ni,(exact_iff_return w h i.val).mpr
    (by rw [← di,ii,← dj,jj])⟩

theorem side_bijective : Function.Bijective (fun e : Side w =>
    (⟨w.edges.p e.val,B.corner_in w _ e.property⟩ : ↥(corners w))) := by
  constructor
  · intro e f eq
    have eq' : w.edges.p e.val = w.edges.p f.val := congrArg Subtype.val eq
    obtain ⟨_,_,un⟩ := B.cover_corner w ((B.mem_corners w).mp (B.corner_in w _ f.property))
    exact Subtype.ext (Subtype.ext ((un e.val.val ⟨e.property,eq'⟩).trans
      (un f.val.val ⟨f.property,rfl⟩).symm))
  intro p
  obtain ⟨d,hd,ext⟩ := (B.profile w).cover _ p.property
  exact ⟨⟨⟨d,((B.profile w).stop _ ext).mpr (hd.symm ▸ p.property)⟩,ext⟩,Subtype.ext hd⟩

def sideCorners (B : Tiling H P) : Side w ≃ ↥(corners w) :=
  Equiv.ofBijective _ (B.side_bijective w)

theorem side_count : Nat.card (Side w) = (corners w).card := by
  rw [Nat.card_congr (sideCorners w B),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem mark_real {i : X} (mark : ¬ Fold w h i) :
    ∃ x : F, x.val = i ∧ ¬ Missing w h x := by
  have re : w.edges.owner i ≠ none := fun e =>
    mark ((B.rim_fold w h (B.exterior_rim w e)).mpr (.inl e))
  have loose : ¬Exact w (i,true) := fun ⟨_,_,_,r⟩ => mark (exact_fold w h r)
  refine ⟨⟨i,re,loose⟩,rfl,fun e => ?_⟩
  have ri := (B.rim_cycle w h (i:=i)).mpr ⟨σ i,sameCycle_apply_right.mpr .rfl,e⟩
  exact mark ((B.rim_fold w h ri).mpr (.inr e))

theorem gap_length (A : Charts w h) (e : Side w) :
    A.pos (σ (gap w h e).val) - A.pos (Δ (gap w h e)).val =
    Real.sqrt (sqDist (w.edges.p e.val) (w.edges.q e.val)) := by
  have hn := mt (B.rim_bank w h A (B.exterior_rim w e.property)).mp (not_not.mpr e.property)
  rw [gap_follow,roll_gap,← A.size,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hn)),neg_sub]

end Tiling

end
end PolygonDissection.Research.RowGraph
