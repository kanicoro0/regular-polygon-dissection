import PolygonDissection.Research.LeafTransport.AlternatingLeaf
import PolygonDissection.LeafCountCore

/-! # First-hit itineraries and elimination of paired flags

For either stage (C/I or M/J), the state is a *flag occurrence*.
The index supplies the colour even if both involutions have the same image. -/
namespace PolygonDissection.Research.LeafTransport

open AlternatingLeaf LeafPairTransport

variable {X : Type*} (C I : X → X)

theorem reach_alt (a : X) (n : ℕ) : Reach C I a (alt C I a n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply ih.tail
    rw [alt_succ]
    unfold stepAt
    split <;> simp [Step]

theorem cross_step (M J : X → X) (a : X) (n : ℕ) : alt M J a (2*n+1) = M (alt M J a (2*n)) := by
  simp [alt, Nat.mul_mod_right]

theorem join_step (M J : X → X) (a : X) (n : ℕ) : alt M J a (2*(n+1)) = J (alt M J a (2*n+1)) := by
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  simp [alt, Nat.add_mod]

section
variable [Finite X] (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x)

include hC hI hfree in
/-- Construct the old existential interface from the first-hit proof. -/
theorem uniqueOther : UniqueOther C I := by
  intro a
  let m := hit C I hC hI a.val a.property
  let b : Leaf I := ⟨alt C I a.val m, (hit_spec C I hC hI _ _).2⟩
  refine ⟨b, ⟨fun h => hit_ne C I hC hfree hI _ _ (congrArg Subtype.val h),
    reach_alt C I _ _⟩, ?_⟩
  intro d hd
  exact Subtype.ext (unique_other C I hC hI _ _ d.property hd.2
    (fun h => hd.1 (Subtype.ext h)))

/-- Any previously constructed partner is the last actual flag. -/
theorem partner_eq_hit (h : UniqueOther C I) (a : Leaf I) :
    (partner C I h a).val = alt C I a.val (hit C I hC hI a.val a.property) := by
  obtain ⟨hne,hr⟩ := partner_spec C I h a
  exact unique_other C I hC hI _ _ (partner C I h a).property hr (fun e => hne (Subtype.ext e))

/-- A reachable flag occurs in the bounded itinerary, in either stage. -/
theorem reach_iff_index (a : Leaf I) (b : X) :
    Reach C I a.val b ↔ ∃ k ≤ hit C I hC hI a.val a.property, alt C I a.val k = b :=
  ⟨reach_mem C I hC hI _ _, fun ⟨k,_,h⟩ => h ▸ reach_alt C I _ k⟩

omit [Finite X] in
include hC hI in
/-- Reversing a first-hit itinerary recovers each prefix state in reverse order. -/
theorem reverse_alt (a : X) {m : ℕ} (hm : m % 2 = 1) (k : ℕ) (hk : k ≤ m) :
    alt C I (alt C I a m) k = alt C I a (m-k) := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    rw [alt_succ, ih (by omega)]
    let j := m-(k+1)
    have hj : m-k = j+1 := by dsimp [j]; omega
    have hp : stepAt C I k = stepAt C I j := by
      unfold stepAt
      rw [show k % 2 = j % 2 by dsimp [j]; omega]
    rw [hj, alt_succ, hp, stepAt_involutive C I hC hI]

/-- One index per open M/J component. The order on keys only chooses its direction.
A geometric identification of corner flags as two per corner gives the count. -/
theorem open_component_count {K : Type*} [Finite K] (corners : Leaf I ≃ K × Bool)
    (key : Leaf I → ℕ) (hk : Function.Injective key) :
    Nat.card (LeafCountCore.Rep key (partner C I (uniqueOther C I hC hI hfree))) =
      Nat.card K := by
  let p := partner C I (uniqueOther C I hC hI hfree)
  have np (a : Leaf I) : p a ≠ a := (partner_spec C I _ a).1
  let e : LeafCountCore.Moved p ≃ Leaf I :=
    ⟨Subtype.val, fun a => ⟨a, np a⟩, fun _ => rfl, fun _ => rfl⟩
  have hc := LeafCountCore.card_moved key hk p (partner_involutive C I hC hI _)
  rw [Nat.card_congr e, Nat.card_congr corners, Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] at hc
  change Nat.card (LeafCountCore.Rep key p) = _
  omega

end
end PolygonDissection.Research.LeafTransport
