import PolygonDissection.LeafVDCornerCoverage
import PolygonDissection.LeafRealAngleFiber
import PolygonDissection.LeafAngleCongruence
import PolygonDissection.LeafComponentRestriction
import PolygonDissection.IntegralAngleFlow

/-! Numeric angle consumer of the existing actual VD graph.
Angle values are supplied by LeafRealAngleFiber.realAngle on each
placement's real-owner restriction of the SAME raw witness.
No direction group, phase, J, or finite boundary root appears here. -/
namespace PolygonDissection.LeafVDAngleBalance
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences
open LeafActualCongruence LeafActualVD LeafVDCornerCoverage
open LeafComponentBalance
open scoped BigOperators
noncomputable section

variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def cornerImage (c : IntrinsicCorner Q) : IntrinsicCorner R := by
  refine ⟨(c.val.1,(f c.val.1).toEquiv c.val.2),?_⟩
  rw [← hf]
  exact (trueCorner_image_iff (f c.val.1) _ _).mpr c.property

def cornerPreimage (c : IntrinsicCorner R) : IntrinsicCorner Q := by
  refine ⟨(c.val.1,(f c.val.1).toEquiv.symm c.val.2),?_⟩
  apply (trueCorner_image_iff (f c.val.1) _ _).mp
  rw [hf,Equiv.apply_symm_apply]
  exact c.property

def intrinsicCongr : IntrinsicCorner Q ≃ IntrinsicCorner R where
  toFun := cornerImage f hf
  invFun := cornerPreimage f hf
  left_inv c := by
    apply Subtype.ext
    exact Prod.ext rfl ((f c.val.1).toEquiv.symm_apply_apply _)
  right_inv c := by
    apply Subtype.ext
    exact Prod.ext rfl ((f c.val.1).toEquiv.apply_symm_apply _)

variable (hstart : ∀ i p, trueCorner (Q i) p → ∃ x, E.owner x = i ∧ E.p x = p)

def Tcorner : Edge E F f ≃ IntrinsicCorner Q :=
  cornerEquiv E F f hf hstart

def Scorner : Edge E F f ≃ IntrinsicCorner R :=
  (Tcorner E F f hf hstart).trans (intrinsicCongr f hf)

variable (angleT : IntrinsicCorner Q → ℝ) (angleS : IntrinsicCorner R → ℝ)

def weight (e : Edge E F f) : ℝ := angleT (edgeCorner E F f hf e)-6

theorem weight_at_S
    (hang : ∀ c, angleS (intrinsicCongr f hf c) = angleT c)
    (e : Edge E F f) :
    weight E F f hf angleT e = angleS (Scorner E F f hf hstart e)-6 := by
  change angleT (edgeCorner E F f hf e)-6 =
    angleS (intrinsicCongr f hf (edgeCorner E F f hf e))-6
  rw [hang]

theorem src_value (e : Edge E F f) :
    (src E F f hf e).val = (false,(Tcorner E F f hf hstart e).val.2) := rfl

theorem dst_value (e : Edge E F f) :
    (dst E F f hf e).val = (true,(Scorner E F f hf hstart e).val.2) := rfl

variable [Fintype (Edge E F f)] [Fintype (V E F)]
variable [Fintype (IntrinsicCorner Q)] [Fintype (IntrinsicCorner R)]

include hstart in
/-- The demand sums each actual corner once at the vertex, through
the actual VD edge bijection. Two slots per corner do not enter. -/
theorem demand_at_T (z : V E F) (hz : z.val.1 = false) :
    demand (src E F f hf) (dst E F f hf) (weight E F f hf angleT) z =
      ∑ c : IntrinsicCorner Q,
        if c.val.2 = z.val.2 then angleT c - 6 else 0 := by
  classical
  unfold demand
  rw [← (Tcorner E F f hf hstart).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  have hs : src E F f hf e = z ↔
      (Tcorner E F f hf hstart e).val.2 = z.val.2 := by
    constructor
    · intro h
      exact congrArg (fun x : V E F => x.val.2) h
    · intro h
      exact Subtype.ext (Prod.ext hz.symm h)
  have hd : dst E F f hf e ≠ z := by
    intro he
    have h := congrArg (fun x : V E F => x.val.1) he
    change true = z.val.1 at h
    simp [hz] at h
  simp only [hs, hd, if_false, sub_zero]
  rfl

include hstart in
theorem demand_at_S (hang : ∀ c, angleS (intrinsicCongr f hf c) = angleT c)
    (z : V E F) (hz : z.val.1 = true) :
    demand (src E F f hf) (dst E F f hf) (weight E F f hf angleT) z =
      -(∑ c : IntrinsicCorner R,
        if c.val.2 = z.val.2 then angleS c - 6 else 0) := by
  classical
  unfold demand
  rw [← Finset.sum_neg_distrib,← (Scorner E F f hf hstart).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  have hd : dst E F f hf e = z ↔
      (Scorner E F f hf hstart e).val.2 = z.val.2 := by
    constructor
    · intro h
      exact congrArg (fun x : V E F => x.val.2) h
    · intro h
      exact Subtype.ext (Prod.ext hz.symm h)
  have hs : src E F f hf e ≠ z := by
    intro he
    have h := congrArg (fun x : V E F => x.val.1) he
    change false = z.val.1 at h
    simp [hz] at h
  rw [weight_at_S E F f hf hstart angleT angleS hang]
  simp [hs,hd]

include hstart in
/-- The two raw local balances have already been computed on the
same intrinsic corners. Apply the sign convention once, at the VD
vertex, rather than separately in the compact and tree arguments. -/
theorem demand_of_local (hang : ∀ c, angleS (intrinsicCongr f hf c) = angleT c)
    (b : V E F → ℤ)
    (hT : ∀ z : V E F, z.val.1 = false →
      (∑ c : IntrinsicCorner Q, if c.val.2 = z.val.2 then angleT c-6 else 0) = (b z : ℝ))
    (hS : ∀ z : V E F, z.val.1 = true →
      (∑ c : IntrinsicCorner R, if c.val.2 = z.val.2 then angleS c-6 else 0) = -(b z : ℝ)) :
    ∀ z, demand (src E F f hf) (dst E F f hf) (weight E F f hf angleT) z =
      (b z : ℝ) := by
  intro z
  cases hz : z.val.1
  · rw [demand_at_T E F f hf hstart angleT z hz,hT z hz]
  · rw [demand_at_S E F f hf hstart angleT angleS hang z hz,hS z hz,neg_neg]

end

section Component
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (u v : E → V) (r : V)

/-- Explicit sign bridge. FiniteSemantics uses T-positive/S-negative;
ReducedIncidence.boundary is destination minus source. -/
theorem boundary_eq_neg_demand (w : E → ℝ) (x : {x : V // x ≠ r}) :
    ReducedIncidence.boundary (K := ℝ) r u v w x =
      - demand u v w x.val := by
  classical
  rw [ReducedIncidence.boundary_apply]
  unfold demand
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

/-- One local integer balance feeds BOTH the component equation and
the tree angle integrality lemma. This theorem is applied to the
component subtypes of LeafVDComponent, not to the full graph. -/
theorem tree_angle_of_demand (hc : ∀ x, Relation.ReflTransGen
    (ReducedIncidence.Adj u v) r x)
    (htree : Fintype.card E + 1 = Fintype.card V)
    (angle : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v (fun e => angle e-6) x = (b x : ℝ)) :
    ∀ e, ∃ k : ℤ, angle e = (k : ℝ) := by
  obtain ⟨z,hz⟩ := AngleFlowBridge.forest_integral r u v hc htree
    (fun x => -b x.val) (fun e => angle e-6) (by
      intro x
      rw [boundary_eq_neg_demand,hb]
      push_cast
      rfl)
  intro e
  refine ⟨z e+6,?_⟩
  push_cast
  linarith [hz e]

/-- Common consumer of one global angle-demand equation. The same
component subtypes, edge weights and rank supply both the compact
balance/rank conditions and the forest integrality implication. -/
theorem component_angle_supply
    [Fintype (LeafVDComponent.CV u v r)] [Fintype (LeafVDComponent.CE u v r)]
    (angle : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v (fun e => angle e-6) x = (b x : ℝ)) :
    (∑ x : LeafVDComponent.CV u v r, b x.val) = 0 ∧
    2*(LeafVDComponent.rank u v r : ℤ) =
      2+∑ x : LeafVDComponent.CV u v r, ((LeafTreeSupport.degree u v x.val : ℤ)-2) ∧
    (LeafVDComponent.rank u v r = 0 →
      ∀ e : LeafVDComponent.CE u v r, ∃ k : ℤ, angle e.val = (k : ℝ)) := by
  classical
  have h := LeafComponentRestriction.component_supply u v r (fun e => angle e-6) b hb
  refine ⟨h.1,h.2,?_⟩
  intro hr
  exact tree_angle_of_demand (LeafVDComponent.src u v r) (LeafVDComponent.dst u v r)
    (LeafVDComponent.base u v r) (LeafVDComponent.connected u v r)
    ((LeafVDComponent.rank_zero_iff u v r).mp hr) (fun e => angle e.val)
    (fun x => b x.val) (fun x =>
      (LeafComponentRestriction.demand_restrict u v r (fun e => angle e - 6) x).trans (hb x.val))

end Component
end PolygonDissection.LeafVDAngleBalance
