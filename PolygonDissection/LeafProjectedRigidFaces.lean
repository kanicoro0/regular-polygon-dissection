import PolygonDissection.LeafProjectedFaceBalance
import PolygonDissection.LeafTrueEdgeSide

/-! Congruence of the projected owner sums follows from the original rigid
motion. Neither the exterior nor a numbering of the pieces is transported. -/
namespace PolygonDissection.LeafProjectedArea

open Set ProblemStatement LeafRawPlacement LeafRigidOrientation LeafActualCongruence
open LeafCornerOccurrences LeafTrueRuns LeafTruePermutation OrientedArea
open scoped BigOperators Classical
noncomputable section

variable {A : Type*} [Fintype A] {Q U : Option A → Set Plane}
variable (w : Raw Q) (s : Raw U)

/-- Restrict the existing genuine edge system to one specified face. -/
def onOwner (i : Option A) :
    EdgeSystem (fun _ : Unit => Q i) (FaceStops w i) where
  owner _ := ()
  p x := w.edges.p x.val
  q x := w.edges.q x.val
  edge x := by
    have he := w.edges.edge x.val
    change LeafTrueEdges.trueEdge (Q x.val.val.1) _ _ at he
    rwa [x.property] at he
  covers _ a b h := by
    obtain ⟨x,hx,he⟩ := w.edges.covers i a b h
    exact ⟨⟨x,hx⟩,rfl,he⟩
  unique x y _ h := Subtype.ext (w.edges.unique x.val y.val (x.property.trans y.property.symm) h)

def MatrixOver (K : Subfield ℝ) (f : RigidMotion) : Prop :=
  (colX f).1 ∈ K ∧ (colY f).1 ∈ K ∧ (colX f).2 ∈ K ∧ (colY f).2 ∈ K

theorem rigid_face_value (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K) (i j : Option A) (f : RigidMotion)
    (cw : ∀ k, IsClosed (Q k)) (rw' : ∀ k, closure (interior (Q k)) = Q k)
    (cs : ∀ k, IsClosed (U k)) (rs : ∀ k, closure (interior (U k)) = U k)
    (hf : f.toEquiv '' Q i = U j) (hm : MatrixOver K f) :
    faceValue s K ℓ j = faceValue w K ℓ i := by
  classical
  let E := onOwner w i
  let T := onOwner s j
  let e := congrEquiv E T (fun _ => f) (fun _ => hf)
  let n : Equiv.Perm (FaceStops w i) := (truePerm w.data).subtypeEquiv
    (fun x => by change x.val.1 = i ↔ (nextTrue w.data x).val.1 = i; rw [nextTrue_owner])
  let a : K := ⟨_,hm.1⟩
  let b : K := ⟨_,hm.2.1⟩
  let c : K := ⟨_,hm.2.2.1⟩
  let d : K := ⟨_,hm.2.2.2⟩
  let h := project K ℓ (f.toEquiv (0,0))
  have hp (x : Plane) : project K ℓ (f.toEquiv x) = affine a b c d h (project K ℓ x) := by
    have lin (k : K) (z : ℝ) : ℓ (z * (k : ℝ)) = k * ℓ z := by
      rw [mul_comm]; exact map_smul ℓ k z
    rw [coordinate_affine f x]
    apply Prod.ext
    · change ℓ ((f.toEquiv (0,0)).1 + x.1 * (a : ℝ) + x.2 * (b : ℝ)) = _
      simp [map_add,lin,affine,project,h]; ring
    · change ℓ ((f.toEquiv (0,0)).2 + x.1 * (c : ℝ) + x.2 * (d : ℝ)) = _
      simp [map_add,lin,affine,project,h]; ring
  let flip := decide (orientation f ≠ 1)
  apply ProjectedCyclicCongruence.signed_congruent_sum n e
    (fun x => project K ℓ (E.p x)) (fun y => project K ℓ (T.p y)) (fun y => project K ℓ (T.q y))
    a b c d h flip
  · apply Subtype.ext
    have he : (↑(a*d-b*c) : ℝ) = orientation f := by
      simp [a,b,c,d,orientation,AffineSectorTransport.det,mul_comm]
    rcases orientation_cases f with ho | ho
    · simpa only [flip,ho,ne_self_iff_false,decide_false,Bool.false_eq_true,if_false,
        Subfield.coe_one] using he.trans ho
    · have hn : orientation f ≠ 1 := by rw [ho]; norm_num
      simpa [flip,hn] using he.trans ho
  · intro x
    have hy := (matchFun_spec E T (fun _ => f) (fun _ => hf) x).2
    have owner : f.toEquiv '' Q x.val.val.1 = U (e x).val.val.1 := by
      rw [x.property,(e x).property,hf]
    have ends := LeafTrueEdgeSide.oriented_ends w cw rw' s x.val (e x).val f cs rs owner hy
    change (project K ℓ (s.edges.p (e x).val),project K ℓ (s.edges.q (e x).val)) = _
    rcases orientation_cases f with ho | ho
    · rw [if_pos ho] at ends
      simp only [flip,ho,ne_self_iff_false,decide_false,Bool.false_eq_true,if_false]
      exact Prod.ext ((congrArg (project K ℓ) (congrArg Prod.fst ends)).trans (hp _))
        ((congrArg (project K ℓ) (congrArg Prod.snd ends)).trans (hp _))
    · rw [if_neg (by rw [ho]; norm_num)] at ends
      have hfneg : flip = true := decide_eq_true (by rw [ho]; norm_num : orientation f ≠ 1)
      rw [if_pos hfneg]
      exact Prod.ext ((congrArg (project K ℓ) (congrArg Prod.fst ends)).trans (hp _))
        ((congrArg (project K ℓ) (congrArg Prod.snd ends)).trans (hp _))

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.rigid_face_value
