import PolygonDissection.Research.RowGraph.PortDirections
import PolygonDissection.Research.RowGraph.TreeProjection

/-! # Projected area only needs the directions of free true edges -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open EndpointGeometry LeafGeometricPairing LeafActualVD LeafSlotPairing
open LeafPairTransport LeafActualCongruence LeafRigidOrientation
open Aligned
open scoped ComplexConjugate

open LeafDirectionalBoundary
variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

/-- Direction vector over the scalar field of the projection. -/
def over (A : Subfield ℝ) (v : ℂ) := v.re ∈ A ∧ v.im ∈ A

theorem aligned_eq {z : ℂ} (n : ‖z‖ = 1) (d : over A z) (x y : ℂ) :
    form l z x y = form l 1 x y := by
  rw [form,det_unit l (by rw [Complex.norm_conj,n]) (by rw [Complex.conj_re];exact d.1)
    (by rw [Complex.conj_im];exact A.neg_mem d.2),form,map_one,one_mul,one_mul]

theorem linear_form (g : RigidMotion) (h : over A (axis g)) (x y : ℂ) :
    form l 1 (linear g x) (linear g y) =
      if orientation g = 1 then form l 1 x y else -(form l 1 x y) := by
  unfold linear
  rw [form,form,map_one,one_mul,one_mul,one_mul,one_mul,det_unit l (axis_norm _) h.1 h.2]
  split
  · rfl
  simp only [det,Complex.conj_re,Complex.conj_im,map_neg,mul_neg,neg_mul,neg_sub]
  ring

def chartArea (p q : Plane) := form l 1 (coord p) (coord q)

theorem chart_motion (g : RigidMotion) (h : over A (axis g)) {p q r s : Plane}
    (ends : (r,s) = if orientation g = 1 then (g.toEquiv p,g.toEquiv q)
      else (g.toEquiv q,g.toEquiv p)) :
    chartArea l r s = chartArea l p q + form l 1 (origin g) (coord q)
      - form l 1 (origin g) (coord p) := by
  rw [chartArea,chartArea,← translate]
  have e (u : Plane) : coord (g.toEquiv u) = linear g (coord u + origin g) := pulled g _
  by_cases pos : orientation g = 1
  · rw [if_pos pos,Prod.mk.injEq] at ends
    rw [ends.1,ends.2,e,e,linear_form l g h,if_pos pos]
  rw [if_neg pos,Prod.mk.injEq] at ends
  rw [ends.1,ends.2,e,e,linear_form l g h,if_neg pos,Aligned.swap,neg_neg]

variable (axes : ∀ i, over A (axis (f i))) (free : ∀ x, D.cutEdge x = x → over A (D.heading x))

include axes
theorem chart_transfer :
    (∑ x, chartArea l (D.T.p x) (D.T.q x)) = ∑ y, chartArea l (D.S.p y) (D.S.q y) := by
  let g (x : Piece D.t) := form l 1 (origin (f (D.T.owner x))) (coord (D.T.p x))
  have eq (x : Piece D.t) : chartArea l (D.S.p (D.matchEdge x)) (D.S.q (D.matchEdge x)) =
      chartArea l (D.T.p x) (D.T.q x) + g (realStep D.t x) - g x := by
    dsimp only [g,T]
    rw [real_step_owner,real_step_point]
    exact chart_motion l _ (axes _) (D.match_oriented x)
  rw [← Equiv.sum_comp D.matchEdge,Finset.sum_congr rfl (fun x _ => eq x),sum_sub_distrib,
    sum_add_distrib,Equiv.sum_comp,add_sub_cancel_right]

include free
/-- Transfer between the two host boundaries. The comparison with
the aligned sum takes place after cancellation, so that only free
edges enter the field condition. -/
theorem free_transfer :
    edgeFace D.t (value l) none = edgeFace D.s (value l) none := by
  let o : Bool → Plane := fun _ => (0,0)
  let read (x : D.AllEdges) :=
    chartArea l (LeafActualPairing.p D.T D.S x) (LeafActualPairing.q D.T D.S x)
  rw [← shifted_zero]
  refine D.compare_boundary l o read ?_ ?_ (D.chart_transfer l axes)
  · intro x h
    rw [view,show o (placement x) = (0,0) from rfl,shifted_zero]
    exact (aligned_eq l (norm_dir _) (free x h) _ _).symm
  intro x h
  obtain ⟨_,r,s⟩ := D.cut_opposite h
  dsimp only [read,chartArea]
  rw [← r,← s,Aligned.swap]

theorem ratio_mem {m n : ℕ} {L M : ℝ}
    (a : Regular H m L) (b : Regular G n M)
    (ha : 2/(m:ℝ) ∈ allowed A) (hb : 2/(n:ℝ) ∈ allowed A) : M/L ∈ A := by
  apply D.ratio_of_transfer a b ha hb (fun _ => (0,0))
  intro g
  rw [shifted_zero]
  exact D.free_transfer g axes free

end
end PolygonDissection.Research.RowGraph.Diagram
