import Mathlib.Logic.Equiv.Defs

/-! Standalone lemmas: corner-indexed true edges and endpoint slots.
The geometry supplies the true-corner successor and the correspondence
of corners, including the orientation-reversing successor law. -/

namespace PolygonDissection.CornerSlots

variable {A : Type*}

def edgeOf (s : A ≃ A) (d : A × Bool) : A :=
  if d.2 then s.symm d.1 else d.1

def slot (s : A ≃ A) (a : A) (b : Bool) : A × Bool :=
  if b then (s a,true) else (a,false)

/-- Both edge ends and both corner sides use the same product type.
This is the only conversion between the two Boolean conventions. -/
def edgeSlots (s : A ≃ A) : (A × Bool) ≃ (A × Bool) where
  toFun d := slot s d.1 d.2
  invFun d := (edgeOf s d,d.2)
  left_inv := by
    rintro ⟨a,b⟩
    cases b <;> simp [slot,edgeOf]
  right_inv := by
    rintro ⟨a,b⟩
    cases b <;> simp [slot,edgeOf]

def cornerFlip (d : A × Bool) : A × Bool := (d.1,!d.2)

def edgeFlip (s : A ≃ A) (d : A × Bool) : A × Bool :=
  if d.2 then (s.symm d.1,false) else (s d.1,true)

theorem edgeFlip_involutive (s : A ≃ A) :
    Function.Involutive (edgeFlip s) := by
  rintro ⟨a,b⟩
  cases b <;> simp [edgeFlip]

theorem edgeOf_flip (s : A ≃ A) (d : A × Bool) :
    edgeOf s (edgeFlip s d) = edgeOf s d := by
  rcases d with ⟨a,b⟩
  cases b <;> simp [edgeOf,edgeFlip]

/-- The whole corner correspondence induces the endpoint correspondence
without choosing a separate map of edges or their endpoints. -/
def congrSlot (c : A → A) (rev : A → Bool) (d : A × Bool) : A × Bool :=
  (c d.1, Bool.xor d.2 (rev d.1))

theorem congrSlot_involutive (c : A → A) (rev : A → Bool)
    (hc : Function.Involutive c) (hr : ∀ a, rev (c a) = rev a) :
    Function.Involutive (congrSlot c rev) := by
  rintro ⟨a,b⟩
  cases b <;> cases h : rev a <;>
    simp [congrSlot,h,hc a,hr]

def congrEdge (s : A ≃ A) (c : A → A) (rev : A → Bool) (a : A) : A :=
  if rev a then s.symm (c a) else c a

/-- The edge map is read off from the corner map. The successor law is
geometric (congruence preserves true edges and their orientation). -/
theorem edgeOf_congrSlot (s : A ≃ A) (c : A → A) (rev : A → Bool)
    (hr : ∀ a, rev (s a) = rev a)
    (hs : ∀ a, c (s a) = if rev a then s.symm (c a) else s (c a))
    (d : A × Bool) :
    edgeOf s (congrSlot c rev d) = congrEdge s c rev (edgeOf s d) := by
  rcases d with ⟨a,b⟩
  cases b
  · cases h : rev a <;> simp [edgeOf,congrSlot,congrEdge,h]
  · have hrev : rev (s.symm a) = rev a := by
      simpa using (hr (s.symm a)).symm
    have hsucc := hs (s.symm a)
    rw [s.apply_symm_apply,hrev] at hsucc
    cases h : rev a
    · simp [edgeOf,congrSlot,congrEdge,h,hrev] at ⊢
      simp [h] at hsucc
      rw [hsucc, s.symm_apply_apply]
    · simp [edgeOf,congrSlot,congrEdge,h,hrev] at ⊢
      simpa [h] using hsucc

end PolygonDissection.CornerSlots
