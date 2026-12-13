import PolygonDissection.LeafPairTransport

/-! Extend boundary-circuit labels across a true edge path.  Closed
paths need no additional labels. Complete the exact-overlap involution
with the local turns on its fixed slots only. -/
namespace PolygonDissection.LeafRibbonColors
open LeafPairTransport
noncomputable section
variable {D B : Type*} (C I : D → D)
variable (hc : Function.Involutive C) (hi : Function.Involutive I)
variable (two : UniqueOther C I) (color : Leaf I → B) (defaultColor : B)
variable (mate : ∀ p, color (partner C I two p) = color p)

include mate in
private theorem agree (a b : Leaf I) (h : Reach C I a.val b.val) : color a = color b := by
  by_cases same : b = a
  · rw [same]
  · rw [← partner_eq C I two a b same h, mate]

def paint (d : D) : B := by
  classical
  exact if h : ∃ a : Leaf I, Reach C I d a.val then color h.choose else defaultColor

include hc hi mate in
theorem at_leaf_of_reach (d : D) (a : Leaf I) (hr : Reach C I d a.val) :
    paint C I color defaultColor d = color a := by
  classical
  let h : ∃ b : Leaf I, Reach C I d b.val := ⟨a,hr⟩
  rw [paint,dif_pos h]
  exact agree C I two color mate _ a ((reach_symmetric C I hc hi h.choose_spec).trans hr)

include hc hi mate in
theorem invariant {d g : D} (hg : Reach C I d g) :
    paint C I color defaultColor d = paint C I color defaultColor g := by
  classical
  by_cases h : ∃ a : Leaf I, Reach C I g a.val
  · obtain ⟨a,ha⟩ := h
    exact (at_leaf_of_reach C I hc hi two color defaultColor mate d a (hg.trans ha)).trans
      (at_leaf_of_reach C I hc hi two color defaultColor mate g a ha).symm
  · have no : ¬∃ a : Leaf I, Reach C I d a.val := by
      rintro ⟨a,ha⟩
      exact h ⟨a,(reach_symmetric C I hc hi hg).trans ha⟩
    simp [paint,no,h]

def complete (J : Leaf I → Leaf I) (d : D) : D := by
  classical
  exact if h : I d = d then (J ⟨d,h⟩).val else I d

theorem complete_leaf (J : Leaf I → Leaf I) (p : Leaf I) :
    complete I J p.val = (J p).val := by simp [complete,p.property]

include hi in
theorem complete_involutive (J : Leaf I → Leaf I) (hj : Function.Involutive J) :
    Function.Involutive (complete I J) := by
  classical
  intro d
  by_cases h : I d = d
  · let p : Leaf I := ⟨d,h⟩
    change complete I J (complete I J p.val) = p.val
    rw [complete_leaf,complete_leaf,hj]
  · have h' : I (I d) ≠ I d := fun eq => h ((hi d).symm.trans eq).symm
    simp only [complete,dif_neg h,dif_neg h',hi d,dif_neg (Ne.symm h)]

theorem complete_free (J : Leaf I → Leaf I) (hj : ∀ a, J a ≠ a) :
    ∀ d, complete I J d ≠ d := by
  classical
  intro d
  by_cases h : I d = d
  · exact fun eq => hj ⟨d,h⟩ (Subtype.ext ((complete_leaf I J ⟨d,h⟩).symm.trans eq))
  · simpa [complete,h] using h

include hc hi mate in
theorem paint_complete (J : Leaf I → Leaf I) (turn : ∀ a, color (J a) = color a)
    (d : D) : paint C I color defaultColor (complete I J d) = paint C I color defaultColor d := by
  classical
  by_cases h : I d = d
  · let p : Leaf I := ⟨d,h⟩
    change paint C I color defaultColor (complete I J p.val) = _
    rw [complete_leaf,at_leaf_of_reach C I hc hi two color defaultColor mate _ (J p) .refl,
      turn,at_leaf_of_reach C I hc hi two color defaultColor mate _ p .refl]
  · rw [complete,dif_neg h]
    exact (invariant C I hc hi two color defaultColor mate
      (.single (Or.inr (rfl : I d = I d)))).symm

end
end PolygonDissection.LeafRibbonColors
#print axioms PolygonDissection.LeafRibbonColors.paint_complete
