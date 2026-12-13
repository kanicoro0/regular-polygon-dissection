import PolygonDissection.LeafTrueEdges
import PolygonDissection.LeafSlotPairing

/-! Finite gluing on the disjoint union of two actual oriented edge sets.
All premises concern endpoint data. No chosen boundary path, direction
phase, angle certificate, or root is needed to obtain the leaf matching. -/
namespace PolygonDissection.LeafGeometricPairing
open ProblemStatement LeafTrueEdges LeafPairTransport LeafSlotPairing
noncomputable section

variable {X Y : Type*} (e : X ≃ Y) (rev : X → Bool)

def across : X ⊕ Y → X ⊕ Y
  | Sum.inl x => Sum.inr (e x)
  | Sum.inr y => Sum.inl (e.symm y)

def acrossReverse : X ⊕ Y → Bool
  | Sum.inl x => rev x
  | Sum.inr y => rev (e.symm y)

theorem across_involutive : Function.Involutive (across e) := by
  intro a
  cases a <;> simp [across]

theorem across_free (a : X ⊕ Y) : across e a ≠ a := by
  cases a <;> simp [across]

theorem across_reverse (a : X ⊕ Y) :
    acrossReverse e rev (across e a) = acrossReverse e rev a := by
  cases a <;> simp [across,acrossReverse]

def placement : X ⊕ Y → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

def starts (px : X → Plane) (py : Y → Plane) : X ⊕ Y → Plane
  | Sum.inl x => px x
  | Sum.inr y => py y

theorem opposite_length {Z B : Type*} (p q : Z → Plane) (side : Z → B)
    {a b : Z} (h : opposite p q side a b) :
    sqDist (p b) (q b) = sqDist (p a) (q a) := by
  rw [← h.2.2,← h.2.1]
  unfold sqDist
  ring

theorem overlap_length {Z B : Type*} (p q : Z → Plane) (side : Z → B)
    (hu : ∀ a b c, opposite p q side a b →
      opposite p q side a c → b = c) (a : Z) :
    sqDist (p (overlap p q side a)) (q (overlap p q side a)) =
      sqDist (p a) (q a) := by
  classical
  by_cases h : ∃ b, opposite p q side a b
  · obtain ⟨b,hb⟩ := h
    rw [overlap_of_opposite p q side hu hb]
    exact opposite_length p q side hb
  · unfold overlap
    rw [dif_neg h]

/-- The length invariant and lifted endpoint reach are delivered by the
same leaf matching, not by separate choices. -/
theorem pairing_with_length {Z B : Type*} [Fintype Z]
    (C : Z → Z) (revC : Z → Bool) (p q : Z → Plane) (side : Z → B)
    (hC : Function.Involutive C) (hfree : ∀ a, C a ≠ a)
    (hr : ∀ a, revC (C a) = revC a)
    (hLen : ∀ a, sqDist (p (C a)) (q (C a)) = sqDist (p a) (q a))
    (hu : ∀ a b c, opposite p q side a b →
      opposite p q side a c → b = c) :
    let I := overlap p q side
    ∃ f : Leaf I → Leaf I, ∃ revL : Leaf I → Bool,
      (∀ a, f a ≠ a) ∧ Function.Involutive f ∧
      (∀ a, revL (f a) = revL a) ∧
      (∀ a, sqDist (p (f a).val) (q (f a).val) =
        sqDist (p a.val) (q a.val)) ∧
      (∀ a b, Reach (lift C revC) (lift I (exactReverse I)) (a.val,b)
        ((f a).val,Bool.xor b (revL a))) := by
  dsimp only
  obtain ⟨f,r,hf,hi,hr',hreach,hslot⟩ :=
    LeafComponentCount.pairing_data_of_involutions C (overlap p q side) revC
      hC (overlap_involutive p q side hu) hfree hr
  refine ⟨f,r,hf,hi,hr',?_,hslot⟩
  intro a
  exact reach_invariant C (overlap p q side)
    (fun x => sqDist (p x) (q x)) hLen (overlap_length p q side hu) (hreach a)

/-- Two actual placements: the only remaining cross-placement input
is the endpoint-preserving/reversing equivalence of the true edges. -/
theorem across_length (px qx : X → Plane) (py qy : Y → Plane)
    (h : ∀ x, sqDist (py (e x)) (qy (e x)) = sqDist (px x) (qx x))
    (a : X ⊕ Y) :
    sqDist (starts px py (across e a)) (starts qx qy (across e a)) =
      sqDist (starts px py a) (starts qx qy a) := by
  cases a with
  | inl x => exact h x
  | inr y =>
    change sqDist (px (e.symm y)) (qx (e.symm y)) = sqDist (py y) (qy y)
    simpa only [Equiv.apply_symm_apply] using (h (e.symm y)).symm

end
end PolygonDissection.LeafGeometricPairing
