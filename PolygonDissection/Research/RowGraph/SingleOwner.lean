import PolygonDissection.Research.RowGraph.OuterOwners

/-! # At least two owners on every nontrivial exterior

A constant boundary word forces every dart of the adjacent piece
to have its twin on the exterior. The owner-colouring is then
constant by vertex rotation and connectivity. No area argument or
extension to an ambient homeomorphism is needed.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
open CellFaceOrder
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "U" => FaceCell (w.s none)
local notation "σ" => w.data.face none

theorem twin_connected (R : Option K → Prop)
    (stable : ∀ d : O, R d.1 → R (w.data.twin d).1) (init : R none) : ∀ j, R j := by
  have local' (a b : O) (he : w.data.start a = w.data.start b) (r : R a.1) : R b.1 := by
    obtain ⟨m,rfl⟩ := w.rotation a b he
    clear he
    induction m with
    | zero => exact r
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact stable _ ih
  intro j
  let a := outsideCell w (cells w none).some
  let b : O := ⟨j,(cells w j).some⟩
  have reach (q) (e : Relation.ReflTransGen
      (fun p z => ∃ d, w.data.start d = p ∧ w.data.finish d = z) (w.data.start a) q) :
      ∃ t : O, w.data.start t = q ∧ R t.1 := by
    induction e with
    | refl => exact ⟨a,rfl,init⟩
    | tail _ edge ih =>
      obtain ⟨d,u,v⟩ := edge
      obtain ⟨t,pt,rt⟩ := ih
      exact ⟨w.data.phi d,(w.data.phi_endpoint d).trans v,local' t d (pt.trans u.symm) rt⟩
  obtain ⟨t,pt,rt⟩ := reach _ (w.connected a b)
  exact local' t b pt rt

theorem propagate (R : O → Prop)
    (step : ∀ d : O, R d → R (w.data.phi d)) (a b : O) (own : a.1 = b.1) (h : R a) :
    R b := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  change i = j at own
  subst j
  obtain ⟨m,rfl⟩ := w.data.reaches i a b
  induction m with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

theorem twins_outer {i : K} (all : ∀ d, owner w d = i)
    (a : O) (ha : a.1 = some i) : (w.data.twin a).1 = none := by
  let R (b : O) := ∃ d : U, w.data.twin (outsideCell w d) = b
  have step (b) (hb : R b) : R (w.data.phi b) := by
    obtain ⟨d,rfl⟩ := hb
    obtain ⟨e,rfl⟩ := (σ).surjective d
    exact ⟨e,(same_two w e ((all e).trans (all _).symm)).symm⟩
  let d := (cells w none).some
  have own := (owner_eq w d).trans ((congrArg some (all d)).trans ha.symm)
  obtain ⟨b,e⟩ := propagate w R step _ a own ⟨d,rfl⟩
  rw [← e,w.data.twin_involutive]
  rfl

theorem unique_owner {i : K} (all : ∀ d, owner w d = i) : ∀ j : K, j = i := by
  let R (a : Option K) := a = none ∨ a = some i
  have step (x : O) (r : R x.1) : R (w.data.twin x).1 := by
    rcases r with h|h
    · obtain ⟨j,d⟩ := x
      change j = none at h
      subst j
      exact .inr ((owner_eq w d).trans (congrArg some (all d)))
    exact .inl (twins_outer w all x h)
  intro j
  exact Option.some.inj ((twin_connected w R step (.inl rfl) (some j)).resolve_left (by simp))

open Finset

def outerOwners := Finset.univ.image (owner w)
def changes := univ.filter (fun d : U => owner w d ≠ owner w (σ d))

theorem mem_owners (d : U) : owner w d ∈ outerOwners w := mem_image_of_mem _ (mem_univ _)

theorem many_owners (two : 1 < Fintype.card K) : 1 < (outerOwners w).card := by
  by_contra! small
  let d := (cells w none).some
  have one : ∀ j, owner w j = owner w d :=
    fun j => card_le_one.mp small _ (mem_owners w j) _ (mem_owners w d)
  have low : (univ : Finset K).card ≤ 1 := card_le_one.mpr
    (fun x _ y _ => (unique_owner w one x).trans (unique_owner w one y).symm)
  exact not_le.mpr two (by rwa [card_univ] at low)

theorem owner_exits (two : 1 < Fintype.card K) (i) (hi : i ∈ outerOwners w) :
    ∃ d ∈ changes w, owner w d = i := by
  by_contra! no
  have step (d : U) (hd : owner w d = i) : owner w (σ d) = i := by
    by_contra ne
    exact no d (mem_filter.mpr ⟨mem_univ _,fun e => ne (e.symm.trans hd)⟩) hd
  obtain ⟨d,_,hd⟩ := mem_image.mp hi
  have one (j) : owner w j = i := by
    obtain ⟨m,rfl⟩ := w.data.reaches none d j
    induction m with
    | zero => exact hd
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  apply not_le.mpr (many_owners w two)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact (one u).trans (one v).symm

include B

theorem changes_image :
    (fun d => start w (σ d)) '' (changes w : Set U) = {x | Joint H P x} := by
  ext p
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact (B.joint_iff w d).mpr (mem_filter.mp hd).2
  intro hp
  change Joint H P p at hp
  obtain ⟨d,rfl⟩ := B.starts_cover w (B.joint_vertex w hp) hp.1
  obtain ⟨i,rfl⟩ := (σ).surjective d
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(B.joint_iff w i).mp hp⟩,rfl⟩

theorem changes_count : {x | Joint H P x}.ncard = (changes w).card := by
  rw [← B.changes_image w,Set.ncard_image_of_injOn]
  · simp
  exact ((start_inj w).comp (σ).injective).injOn

theorem owners_le_contacts (two : 1 < Fintype.card K) :
    (outerOwners w).card ≤ {x | Joint H P x}.ncard := by
  rw [B.changes_count w]
  exact card_le_card_of_surjOn (owner w) (fun i hi => owner_exits w two i hi)

theorem corner_owner {z : Plane} (h : trueCorner H z) : ∃ i ∈ outerOwners w, z ∈ P i := by
  have m := (B.mem_corners w).mpr h
  obtain ⟨d,rfl⟩ := B.starts_cover w (mem_filter.mp m).1 h.1
  exact ⟨_,mem_owners w d,(B.owner_mem w d).1⟩

theorem joint_lower (two : 1 < Fintype.card K) : 2 ≤ {x | Joint H P x}.ncard := by
  obtain ⟨w⟩ := B.raw
  exact le_trans (many_owners w two) (B.owners_le_contacts w two)

end Tiling

end
end PolygonDissection.Research.RowGraph
