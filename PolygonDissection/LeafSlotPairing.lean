import PolygonDissection.LeafPairTransport

/-!
# Leaf endpoints in the edge-indexed product convention

Use CornerSlots.edgeSlots to move between corner-indexed slots and
edge-indexed slots before applying this interface. No new graph or
finite-model numbering is introduced here.
-/
namespace PolygonDissection.LeafSlotPairing
open LeafPairTransport
noncomputable section

variable {X : Type*}
variable (C I : X → X) (Cs Is : X × Bool → X × Bool)

def flip (d : X × Bool) : X × Bool := (d.1,!d.2)

theorem flip_involutive : Function.Involutive (flip : X × Bool → X × Bool) := by
  rintro ⟨a,b⟩
  cases b <;> rfl

/-- Reflection of fixed status identifies slot leaves with base leaves
times Bool, without counting either type. -/
def leafSlots (hf : ∀ d, Is d = d ↔ I d.1 = d.1) :
    Leaf I × Bool ≃ Leaf Is where
  toFun d := ⟨(d.1.val,d.2),(hf _).mpr d.1.property⟩
  invFun d := (⟨d.val.1,(hf d.val).mp d.property⟩,d.val.2)
  left_inv := by
    rintro ⟨⟨a,ha⟩,b⟩
    rfl
  right_inv := by
    rintro ⟨⟨a,b⟩,h⟩
    rfl

def slotPartner (h : UniqueOther Cs Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1) :
    Leaf I × Bool → Leaf I × Bool :=
  fun d => (leafSlots I Is hf).symm
    (partner Cs Is h (leafSlots I Is hf d))

theorem slotPartner_involutive (h : UniqueOther Cs Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1)
    (hC : Function.Involutive Cs) (hI : Function.Involutive Is) :
    Function.Involutive (slotPartner I Cs Is h hf) := by
  intro d
  unfold slotPartner
  simp only [(leafSlots I Is hf).apply_symm_apply]
  simp only [partner_involutive Cs Is hC hI h ((leafSlots I Is hf) d),
    (leafSlots I Is hf).symm_apply_apply]

theorem slotPartner_base (h : UniqueOther C I) (hs : UniqueOther Cs Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1)
    (hC : ∀ d, (Cs d).1 = C d.1) (hI : ∀ d, (Is d).1 = I d.1)
    (d : Leaf I × Bool) :
    (slotPartner I Cs Is hs hf d).1 = partner C I h d.1 := by
  apply Subtype.ext
  exact partner_projection C I Cs Is h hs Prod.fst hC hI hf
    (leafSlots I Is hf d)

theorem slotPartner_flip (hs : UniqueOther Cs Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1)
    (hC : ∀ d, flip (Cs d) = Cs (flip d))
    (hI : ∀ d, flip (Is d) = Is (flip d))
    (a : Leaf I) (b : Bool) :
    (slotPartner I Cs Is hs hf (a,!b)).2 =
      !(slotPartner I Cs Is hs hf (a,b)).2 := by
  have he := partner_commutes Cs Is flip hs hC hI
    flip_involutive.injective (leafSlots I Is hf (a,b))
  have hb := congrArg Prod.snd he
  exact hb.symm

/-- The finite leaf pairing and reversal bit are read from the same
slot involution. All remaining geometric invariants can be transported
along the returned reachability, with no reconstruction of paths. -/
theorem pairing_data (h : UniqueOther C I) (hs : UniqueOther Cs Is)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hCs : Function.Involutive Cs) (hIs : Function.Involutive Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1)
    (hpC : ∀ d, (Cs d).1 = C d.1) (hpI : ∀ d, (Is d).1 = I d.1)
    (hvC : ∀ d, flip (Cs d) = Cs (flip d))
    (hvI : ∀ d, flip (Is d) = Is (flip d)) :
    ∃ p : Leaf I → Leaf I, ∃ rev : Leaf I → Bool,
      (∀ a, p a ≠ a) ∧ Function.Involutive p ∧
      (∀ a, rev (p a) = rev a) ∧
      (∀ a, Reach C I a.val (p a).val) ∧
      (∀ a b, Reach Cs Is (a.val,b)
        ((p a).val,Bool.xor b (rev a))) := by
  let p := partner C I h
  let M := slotPartner I Cs Is hs hf
  let rev (a : Leaf I) := (M (a,false)).2
  have hform (a : Leaf I) (b : Bool) :
      M (a,b) = (p a,Bool.xor b (rev a)) := by
    apply Prod.ext
    · exact slotPartner_base C I Cs Is h hs hf hpC hpI (a,b)
    · exact bit_map_xor (fun b => (M (a,b)).2)
        (slotPartner_flip I Cs Is hs hf hvC hvI a) b
  have hm := slotPartner_involutive I Cs Is hs hf hCs hIs
  refine ⟨p,rev,fun a => (partner_spec C I h a).1,
    partner_involutive C I hC hI h,paired_xor_symmetric p rev M hm hform,
    fun a => (partner_spec C I h a).2,?_⟩
  intro a b
  have hr := (partner_spec Cs Is hs (leafSlots I Is hf (a,b))).2
  have he : leafSlots I Is hf (M (a,b)) =
      partner Cs Is hs (leafSlots I Is hf (a,b)) :=
    (leafSlots I Is hf).apply_symm_apply _
  rw [← he,hform] at hr
  exact hr


/-- The standard edge-indexed lift of a map and a reversal bit. -/
def lift (f : X → X) (r : X → Bool) (d : X × Bool) : X × Bool :=
  (f d.1,Bool.xor d.2 (r d.1))

theorem lift_involutive (f : X → X) (r : X → Bool)
    (hf : Function.Involutive f) (hr : ∀ a, r (f a) = r a) :
    Function.Involutive (lift f r) := by
  rintro ⟨a,b⟩
  cases b <;> cases h : r a <;> simp [lift,hf a,hr a,h]

theorem lift_flip (f : X → X) (r : X → Bool) (d : X × Bool) :
    flip (lift f r d) = lift f r (flip d) := by
  rcases d with ⟨a,b⟩
  cases b <;> cases h : r a <;> simp [lift,flip,h]

/-- Complete overlap exchanges the two endpoints when nonfixed, and
leaves both endpoints fixed on an unmatched true edge. -/
noncomputable def exactReverse (f : X → X) (a : X) : Bool := by
  classical
  exact decide (f a ≠ a)

theorem exactReverse_invariant (f : X → X) (hf : Function.Involutive f)
    (a : X) : exactReverse f (f a) = exactReverse f a := by
  classical
  by_cases h : f a = a
  · rw [h]
  · have hn : f (f a) ≠ f a := by rw [hf]; exact Ne.symm h
    simp [exactReverse,h,hn]

theorem exactLift_fixed (f : X → X) (d : X × Bool) :
    lift f (exactReverse f) d = d ↔ f d.1 = d.1 := by
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    rcases d with ⟨a,b⟩
    change f a = a at h
    classical
    cases b <;> simp [lift,exactReverse,h]

/-- Canonical edge lifts supply all projection, flip and fixedness
obligations of pairing_data. Geometry identifies the actual lifts
with these formulas; the leaf-count theorem supplies h and hs. -/
theorem pairing_data_canonical (revC : X → Bool)
    (h : UniqueOther C I)
    (hs : UniqueOther (lift C revC) (lift I (exactReverse I)))
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hr : ∀ a, revC (C a) = revC a) :
    ∃ p : Leaf I → Leaf I, ∃ rev : Leaf I → Bool,
      (∀ a, p a ≠ a) ∧ Function.Involutive p ∧
      (∀ a, rev (p a) = rev a) ∧
      (∀ a, Reach C I a.val (p a).val) ∧
      (∀ a b, Reach (lift C revC) (lift I (exactReverse I)) (a.val,b)
        ((p a).val,Bool.xor b (rev a))) :=
  pairing_data C I (lift C revC) (lift I (exactReverse I)) h hs hC hI
    (lift_involutive C revC hC hr)
    (lift_involutive I (exactReverse I) hI (exactReverse_invariant I hI))
    (exactLift_fixed I) (fun _ => rfl) (fun _ => rfl)
    (lift_flip C revC) (lift_flip I (exactReverse I))

end
end PolygonDissection.LeafSlotPairing
