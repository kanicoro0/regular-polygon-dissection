import PolygonDissection.Research.RowGraph.Motion
import PolygonDissection.Research.RowGraph.Regular
import PolygonDissection.LeafDirectionalBoundary

/-! # Projected boundary sums for one subdivision -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealPieces LeafTrueRuns LeafDirectionalBoundary LeafProjectedArea LeafActualCongruence
open Aligned
open scoped ComplexConjugate Real
variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

def realStep : Equiv.Perm (Piece w) :=
  (truePerm D).subtypeEquiv (by
    intro x
    change (∃ i, x.val.1 = some i) ↔ ∃ i, (nextTrue D x).val.1 = some i
    rw [nextTrue_owner])

theorem real_step_eq (x : Piece w) : (realStep w x).val = truePerm D x.val := rfl

theorem real_step_owner (x : Piece w) : (system w).owner (realStep w x) = (system w).owner x := by
  apply Option.some.inj
  rw [← show w.edges.owner (realStep w x).val = some ((system w).owner (realStep w x)) from
    realOwner_spec _ _ _,← show w.edges.owner x.val = some ((system w).owner x) from
    realOwner_spec _ _ _]
  exact nextTrue_owner D _

theorem real_step_point (x : Piece w) : (system w).p (realStep w x) = (system w).q x := rfl

def faceStep (i : Option K) : Equiv.Perm (FaceStops w i) :=
  (truePerm D).subtypeEquiv (fun x => by
    change x.val.1 = i ↔ (nextTrue D x).val.1 = i
    rw [nextTrue_owner])

def faceSplit : Piece w ≃ (Σ i, FaceStops w (some i)) where
  toFun x := ⟨(system w).owner x,⟨x.val,realOwner_spec w.edges Option.some x⟩⟩
  invFun y := ⟨y.2.val,⟨y.1,y.2.property⟩⟩
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨i,z⟩
    let x : Piece w := ⟨z.val,⟨i,z.property⟩⟩
    have e : (system w).owner x = i :=
      Option.some.inj ((realOwner_spec w.edges Option.some x).symm.trans z.property)
    apply Sigma.ext e
    exact (Subtype.heq_iff_coe_eq (fun d => by
      change d.val.1 = some ((system w).owner x) ↔ d.val.1 = some i
      rw [e])).mpr rfl

theorem sum_pieces (v : Plane → Plane → ℝ) :
    (∑ x : Piece w, v ((system w).p x) ((system w).q x)) =
    ∑ i, edgeFace w v (some i) := by
  let F (x : Σ i, FaceStops w (some i)) := v (w.edges.p x.2.val) (w.edges.q x.2.val)
  exact (Equiv.sum_comp (faceSplit w) F).trans (Fintype.sum_sigma F)

variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

theorem shifted_balance (o : Plane) :
    edgeFace w (shifted l o) none +
      ∑ x : Piece w, shifted l o ((system w).p x) ((system w).q x) = 0 := by
  rw [sum_pieces]
  apply balance_rule
  · exact fun p q => Aligned.reverse _ _ _
  intro p q r k hx hy
  apply eq_sub_of_add_eq
  apply Aligned.subdivision l _ _ _ (r := k)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  apply Complex.ext <;> simp [coord,Complex.mul_re,Complex.mul_im,hx,hy]

theorem projected_balance :
    edgeFace w (value l) none + ∑ x : Piece w, value l ((system w).p x) ((system w).q x) = 0 := by
  rw [← shifted_zero]
  exact shifted_balance w l (0,0)

/-- Move the origin independently on each selected owner. At a corner
where the two frames need not agree, it suffices to leave that owner's
origin unchanged. The difference is a telescoping sum on the selected cycles. -/
theorem selected_origins (keep : Piece w → Prop) (step : ∀ x, keep (realStep w x) ↔ keep x)
    (u v : K → ℂ) (agree : ∀ x : Piece w, keep x → rawAngle D x.val.val / π ∉ allowed A →
      u ((system w).owner x) = v ((system w).owner x)) :
    (∑ x : Piece w, if keep x then edge l (coord ((system w).p x) + u ((system w).owner x))
      (coord ((system w).q x) + u ((system w).owner x)) else 0) =
    ∑ x : Piece w, if keep x then edge l (coord ((system w).p x) + v ((system w).owner x))
      (coord ((system w).q x) + v ((system w).owner x)) else 0 := by
  let E := system w
  let R (x : Piece w) (p) := correction l (E.p x) (E.q x) (u (E.owner x)) p -
    correction l (E.p x) (E.q x) (v (E.owner x)) p
  let F (x : Piece w) := if keep x then R x (E.p x) else 0
  have cancel (x : Piece w) (k : keep x) : R x (E.q x) = F (realStep w x) := by
    have next := (step x).mpr k
    dsimp only [F,R,E]
    rw [if_pos next,real_step_point,real_step_owner]
    by_cases a : rawAngle D (realStep w x).val.val / π ∈ allowed A
    · rw [real_step_eq,chord_angle] at a
      rw [same_corner l (E.edge x).1 a,same_corner l (E.edge x).1 a]
      rfl
    have t := agree _ next a
    rw [real_step_owner] at t
    rw [t,sub_self,sub_self]
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  refine Eq.trans (b := ∑ x, (F (realStep w x) - F x)) ?_
    (by rw [Finset.sum_sub_distrib,Equiv.sum_comp,sub_self])
  apply Finset.sum_congr rfl
  intro x _
  by_cases k : keep x
  · rw [if_pos k,if_pos k,← cancel x k,edge_translate,edge_translate,show F x = R x (E.p x) from if_pos k]
    dsimp only [E,R,correction,vector_diff]
    ring
  simp only [F,if_neg k,if_neg (mt (step x).mp k)]

/-- Only selected cycles have to satisfy the angle condition. The
translation may vary by owner. We never require the motion to have
coefficients over the smaller field. -/
theorem selected_translate (keep : Piece w → Prop) (step : ∀ x, keep (realStep w x) ↔ keep x)
    (angles : ∀ x : Piece w, keep x → rawAngle D x.val.val / π ∈ allowed A)
    (t : K → ℂ) :
    (∑ x : Piece w, if keep x then edge l (coord ((system w).p x) + t ((system w).owner x))
      (coord ((system w).q x) + t ((system w).owner x)) else 0) =
    ∑ x : Piece w, if keep x then value l ((system w).p x) ((system w).q x) else 0 := by
  simpa only [add_zero, value] using
    selected_origins w l keep step t (fun _ => 0) (fun x h n => (n (angles x h)).elim)

end
end PolygonDissection.Research.RowGraph
