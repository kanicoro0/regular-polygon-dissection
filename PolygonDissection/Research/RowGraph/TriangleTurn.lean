import PolygonDissection.Research.RowGraph.ThreeElements
import PolygonDissection.Research.RowGraph.SelfReturns
import PolygonDissection.Research.RowGraph.RimSign
import PolygonDissection.Research.RowGraph.OneSeam

/-! # Order of returns on the three sides of a triangle -/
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

local notation "R" => Side D.s
local notation "J" => nearEnd D.s D.hs

variable (b : Equiangular G 3) {U : D.Cluster} (tri : D.sCount U = 3) (tr : D.disk U)
local notation "P₂" => D.rightPort
local notation "path" => Cut.cls (Wiring.cut (D.wiring p))

include b tri

theorem tip_colour (s : R) (t : Bool) : D.cluster (D.end₂ s t) = U := by
  have h : U.val ∩ D.rightSet = D.rightSet :=
    eq_of_subset_of_card_le inter_subset_right (le_of_eq ((D.right_size b).trans tri.symm))
  exact (D.cluster_iff _ _).mpr
    (mem_inter.mp (show D.end₂ s t ∈ U.val ∩ D.rightSet by rw [h];exact D.end₂_mem s t)).1

include tr

/-- Completing a nontrivial return would give a transposition.
A single tree has even return sign. -/
theorem third_return {u s t : R}
    (one : path (P₂ u false) = path (P₂ u true))
    (ret : path (P₂ s false) = path (P₂ t true)) : s = t := by
  have pair (d) (h : (N).join d = d) :
      path (P₂ u false) = path d ↔ D.site d = if d.2 then D.end₂ u true else D.end₂ u false :=
    D.cap_test p (D.port_fixed p u false) (D.port_fixed p u true) rfl rfl one d h
  by_contra st
  have su : s ≠ u := by
    rintro rfl
    exact st (D.end₂_inj (s := t) (t := s) (b := true) ((pair _ (D.port_fixed p t true)).mp ret)).symm
  have tu : t ≠ u := by
    rintro rfl
    exact st (D.end₂_inj (s := s) (t := t) (b := false) ((pair _ (D.port_fixed p s false)).mp
      (one.trans ret.symm)))
  have size : Fintype.card R = 3 := by
    rw [← Nat.card_eq_fintype_card,D.right.side_count,← D.right_count,D.right_size b]
  have trees (C : D.Cluster) (h : 0 < D.sCount C) : D.disk C := by
    obtain ⟨v,m⟩ := card_pos.mp h
    obtain ⟨w,rfl⟩ := D.end₂_all (mem_inter.mp m).2 false
    rw [← (D.cluster_iff _ _).mpr (mem_inter.mp m).1,D.tip_colour b tri w false]
    exact tr
  have count : (univ.image D.rightColour).card = 1 := by
    rw [show D.rightColour = fun _ => U from funext fun v => D.tip_colour b tri v false,
      image_const (univ_nonempty_iff.mpr ⟨s⟩),card_singleton]
  have all := three_exhaust size st su tu
  have signs := D.rim_sign p (Equiv.swap s t) t trees (by
    intro z ne
    rcases all z with rfl|rfl|rfl
    · rw [Equiv.swap_apply_left]
      exact ret
    · exact (ne rfl).elim
    rw [Equiv.swap_apply_of_ne_of_ne su.symm tu.symm]
    exact one)
  rw [count,Equiv.Perm.sign_swap st] at signs
  exact (by decide : (-1 : ℤˣ) ≠ (-1) ^ (1 + (1:ℕ))) signs

theorem triangle_returns {u}
    (one : path (P₂ u false) = path (P₂ u true)) (no : ¬ (N).SameOrder true) :
    (N).SelfReturns true := by
  have opp (s t) (h : path (P₂ s false) = path (P₂ t true)) :
      (N).node (P₂ s false) = (N).node (P₂ t true) := by
    have r := D.third_return p b tri tr one h
    subst t
    change (N).next.symm (P₂ s false).1 = (P₂ s true).1
    apply (N).next.symm_apply_eq.mpr
    rw [D.wire_track]
    rfl
  intro d e f g v w h
  by_cases eq : e = d
  · rw [eq]
  have ne : d.2 ≠ e.2 := by
    obtain ⟨i,a⟩ := d
    obtain ⟨j,c⟩ := e
    rintro (a' : a = c)
    subst c
    exact no ⟨_,_,_,v,w,⟨a,f⟩,⟨a,g⟩,.inr ⟨f,g,eq,h⟩⟩
  obtain ⟨s,m⟩ := D.port_rep p f v
  obtain ⟨t,n⟩ := D.port_rep p g w
  have hb := Bool.eq_not_of_ne (Ne.symm ne)
  rw [hb] at n
  cases bd : d.2 <;> rw [bd] at n m <;> rw [← n,← m] at h ⊢
  · exact opp s t h
  exact (opp t s h.symm).symm

end
end PolygonDissection.Research.RowGraph.Diagram
