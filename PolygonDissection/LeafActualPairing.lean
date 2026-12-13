import PolygonDissection.LeafActualCongruence
import PolygonDissection.LeafOverlapGeometry

/-! Both geometric involutions, their reversal bits and the length
invariant on one and the same edge enumeration. -/
namespace PolygonDissection.LeafActualPairing
open Set ProblemStatement LeafTrueEdges LeafActualCongruence
open LeafGeometricPairing LeafPairTransport LeafSlotPairing LeafOverlapGeometry
noncomputable section
variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)

theorem opposite_other_owner {x y : X}
    (h : E.p x = E.q y ∧ E.q x = E.p y) :
    E.owner x ≠ E.owner y := by
  intro ho
  have he := E.unique x y ho (Or.inr h)
  exact (E.edge x).1 (by simpa only [he] using h.1)

theorem opposite_unique (V : Finset Plane)
    (hc : ∀ i, IsClosed (Q i))
    (htwo : ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ Q i → z ∈ Q j → z ∈ Q k →
      k = i ∨ k = j)
    (a b c : X) (hb : E.p a = E.q b ∧ E.q a = E.p b)
    (hd : E.p a = E.q c ∧ E.q a = E.p c) : b = c := by
  obtain ⟨z,hz,hzV⟩ := segment_avoids_finite V (E.p a) (E.q a) (E.edge a).1
  have hza : z ∈ frontier (Q (E.owner a)) := (E.edge a).2.2.2.1 hz
  have hzb : z ∈ frontier (Q (E.owner b)) := by
    apply (E.edge b).2.2.2.1
    rw [← hb.2,← hb.1,segment_symm]
    exact hz
  have hzc : z ∈ frontier (Q (E.owner c)) := by
    apply (E.edge c).2.2.2.1
    rw [← hd.2,← hd.1,segment_symm]
    exact hz
  rw [(hc _).frontier_eq] at hza hzb hzc
  have ho := htwo z hzV _ _ _ (opposite_other_owner E hb) hza.1 hzb.1 hzc.1
  exact E.unique b c ((ho.resolve_left (opposite_other_owner E hd).symm).symm)
    (Or.inl ⟨hb.2.symm.trans hd.2,hb.1.symm.trans hd.1⟩)

variable (V W : Finset Plane)
variable (hQ : ∀ i, IsClosed (Q i)) (hR : ∀ i, IsClosed (R i))
variable (htQ : ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ Q i → z ∈ Q j → z ∈ Q k →
      k = i ∨ k = j)
variable (htR : ∀ z ∉ W, ∀ i j k, i ≠ j → z ∈ R i → z ∈ R j → z ∈ R k →
      k = i ∨ k = j)

def p : X ⊕ Y → Plane := starts E.p F.p
def q : X ⊕ Y → Plane := starts E.q F.q

include hQ hR htQ htR in
theorem combined_opposite_unique (a b c : X ⊕ Y)
    (h : opposite (p E F) (q E F) placement a b)
    (g : opposite (p E F) (q E F) placement a c) : b = c := by
  cases a <;> cases b <;> cases c <;>
    simp only [opposite,placement,p,q,starts,Bool.false_eq_true,Bool.true_eq_false,
      true_and,false_and] at h g
  all_goals try contradiction
  · exact congrArg Sum.inl (opposite_unique E V hQ htQ _ _ _ h g)
  · exact congrArg Sum.inr (opposite_unique F W hR htR _ _ _ h g)

variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def C : X ⊕ Y → X ⊕ Y := across (congrEquiv E F f hf)
def revC : X ⊕ Y → Bool :=
  acrossReverse (congrEquiv E F f hf) (congrReverse E F f hf)
def I : X ⊕ Y → X ⊕ Y := overlap (p E F) (q E F) placement

include hQ hR htQ htR in
theorem actual_leaf_pairing [Fintype X] [Fintype Y] :
    ∃ partner : Leaf (I E F) → Leaf (I E F),
    ∃ reverse : Leaf (I E F) → Bool,
      (∀ a, partner a ≠ a) ∧ Function.Involutive partner ∧
      (∀ a, reverse (partner a) = reverse a) ∧
      (∀ a, sqDist (p E F (partner a).val) (q E F (partner a).val) =
        sqDist (p E F a.val) (q E F a.val)) ∧
      (∀ a b, Reach (lift (C E F f hf) (revC E F f hf))
        (lift (I E F) (exactReverse (I E F))) (a.val,b)
        ((partner a).val,Bool.xor b (reverse a))) := by
  exact pairing_with_length (C E F f hf) (revC E F f hf) (p E F) (q E F) placement
    (across_involutive _) (across_free _) (across_reverse _ _)
    (across_length _ _ _ _ _ (congrEquiv_length E F f hf))
    (combined_opposite_unique E F V W hQ hR htQ htR)

end
end PolygonDissection.LeafActualPairing
