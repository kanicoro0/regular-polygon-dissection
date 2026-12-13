import PolygonDissection.Research.RowGraph.MixedCorners
import PolygonDissection.Research.RowGraph.BalancedSeams
import PolygonDissection.Research.RowGraph.FromDissection

/-! # Only one split side of the hexagon is left on a vertex tree -/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}

open Tiling EndpointGeometry Finset

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs
include D pos eq three

/-- A visible component off the trees must contain a hexagon seam.
Here the angle equation has already exhausted all the corner budget. -/
theorem outside :
    ∃ s ∈ splitSides D.s D.hs, ¬D.disk (D.cluster (D.mid₂ s)) := by
  obtain ⟨l,r⟩ := saturated D pos eq three
  have a := (triangle_regular pos).2.2
  have b := hexagon_regular.2.2
  have h := D.loaded a.toEquiangular b.toEquiangular (.inl rfl) three
    (split_counts D pos eq three).2.2.2.2
  obtain ⟨B,t,m⟩ := D.outside_mark l r (D.visible_of_regular a b (by decide))
    (fun C => (h C).2.1.mp)
  have z := (h B).2.2 (mt (h B).2.1.mp t)
  obtain ⟨u,v,_⟩ := (palette D pos eq three B).resolve_left (fun g => t g.1)
  obtain ⟨x,hx,mx,k⟩ := D.opposite_mark B false (D.left_turn a.toEquiangular) v (by
    change (B.val ∩ D.hostSet false).card = 0 at u
    simp [u,z,m])
  rcases D.mid_all l r mx with ⟨s,_,rfl⟩|⟨s,sp,rfl⟩
  · exact Bool.noConfusion (show false = true from k)
  exact ⟨s,sp,by rwa [(D.cluster_iff _ _).mpr hx]⟩

/-- A hexagon seam in a component without triangle corners forces
the remaining triangle seam there. The estimate holds also on a
tree with three hexagon corners, since their total angle is exactly
one full turn. -/
theorem off_tip (u : L) (miss : ∀ s, D.r (D.cluster (D.mid₁ s)) = 0 → s = u)
    {s : R} (sp : s ∈ splitSides D.s D.hs)
    (zero : D.r (D.cluster (D.mid₂ s)) = 0) :
    D.cluster (D.mid₁ u) = D.cluster (D.mid₂ s) ∧
    ((D.cluster (D.mid₂ s)).val ∩ D.joints true).card ≤ 1 := by
  let C := D.cluster (D.mid₂ s)
  let J := C.val ∩ D.joints true
  have jp : 0 < J.card := card_pos.mpr ⟨_,mem_inter.mpr
    ⟨(D.cluster_iff _ _).mp rfl,(D.mid₂_mem sp).2⟩⟩
  have cost : 2 * J.card ≤ D.eCount C := by
    have h := (D.loaded (triangle_regular pos).2.2.toEquiangular
      hexagon_regular.2.2.toEquiangular (.inl rfl) three
      (split_counts D pos eq three).2.2.2.2 C).1
    change D.r C = 0 at zero
    rw [Diagram.hexLoad,zero] at h
    simp only [Nat.cast_zero,mul_zero,zero_add] at h
    have e := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at e
    have k := D.joint_budget C true (D.right_turn hexagon_regular.2.2.toEquiangular) zero
    rw [show (C.val ∩ D.hostSet true).card = D.sCount C from rfl] at k
    push_cast at k
    have k' : 2 * (J.card : ℝ) ≤ D.eCount C := by linarith only [k,e]
    exact_mod_cast k'
  have sub : C.val ∩ D.marks ⊆ insert (D.mid₁ u) J := by
    intro x hx
    obtain ⟨b,m⟩ := mem_inter.mp hx
    obtain ⟨l,r⟩ := saturated D pos eq three
    rcases D.mid_all l r m with ⟨v,_,rfl⟩|⟨v,vp,rfl⟩
    · exact mem_insert.mpr (.inl (congrArg D.mid₁ (miss _
        (((D.cluster_iff _ _).mpr b).symm ▸ zero))))
    exact mem_insert_of_mem (mem_inter.mpr ⟨b,(D.mid₂_mem vp).2⟩)
  have bound : D.eCount C ≤ J.card + 1 := (card_le_card sub).trans (card_insert_le _ _)
  refine ⟨?_,by change J.card ≤ 1; omega⟩
  by_contra miss
  have h : D.eCount C ≤ J.card := card_le_card (fun x hx =>
    (mem_insert.mp (sub hx)).resolve_left (fun e =>
      miss ((D.cluster_iff _ _).mpr (e ▸ (mem_inter.mp hx).1))))
  omega

theorem unique_tree_seam :
    ∃ t ∈ splitSides D.s D.hs, 0 < D.r (D.cluster (D.mid₂ t)) ∧
      ∀ s ∈ splitSides D.s D.hs, D.disk (D.cluster (D.mid₂ s)) → s = t := by
  obtain ⟨ex,w⟩ := exceptional_seam D pos eq three
  obtain ⟨s,sp,nd⟩ := outside D pos eq three
  have num := (split_counts D pos eq three).2.1
  obtain ⟨t,h⟩ := card_eq_one.mp (show ((splitSides D.s D.hs).erase s).card = 1 by
    rw [card_erase_of_mem sp,num])
  obtain ⟨ne,tp⟩ := mem_erase.mp (show t ∈ (splitSides D.s D.hs).erase s by simp [h])
  refine ⟨t,tp,?_,fun i hi tree => ?_⟩
  · obtain ⟨nil,_,_⟩ := (palette D pos eq three _).resolve_left (fun g => nd g.1)
    obtain ⟨u,low⟩ := off_tip D pos eq three ex w sp nil
    apply Nat.pos_of_ne_zero
    intro z
    have f := (off_tip D pos eq three ex w tp z).1.symm.trans u
    exact ne (D.mid₂_inj tp sp (card_le_one.mp low _
      (mem_inter.mpr ⟨(D.cluster_iff _ _).mp f,(D.mid₂_mem tp).2⟩) _
      (mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,(D.mid₂_mem sp).2⟩)))
  have m := mem_erase.mpr (And.intro (show i ≠ s from fun e => nd (e ▸ tree)) hi)
  rwa [h,mem_singleton] at m

end
end PolygonDissection.Research.RowGraph.Hex
