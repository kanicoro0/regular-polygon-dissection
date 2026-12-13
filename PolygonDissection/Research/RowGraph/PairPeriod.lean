import Mathlib.Dynamics.PeriodicPts.Lemmas
import PolygonDissection.LeafPairTransport

/-! # Endpoints as half-periods of a product of two involutions

For a port fixed by I, the product T = I ∘ C runs along a chain
and back. The only possible second fixed port lies exactly half
a period away. If C is free, no period starting here can be odd.
This does not require finiteness of the port set.
-/
namespace PolygonDissection.Research.RowGraph
open Function LeafPairTransport
noncomputable section

namespace PairPeriod

variable {X : Type*} (C I : X → X) (c : Involutive C) (i : Involutive I)
local notation "T" => I ∘ C

include c i

/-- Reflecting after n steps retraces them. -/
theorem reverse (x : X) (n : ℕ) : (T)^[n] (I ((T)^[n] x)) = I x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,iterate_succ_apply' _ n x]
    simpa only [comp_apply,i _,c _] using ih

theorem fixed (a : Leaf I) (n : ℕ) :
    I ((T)^[n] a.val) = (T)^[n] a.val ↔ IsPeriodicPt (T) (2*n) a.val := by
  change _ ↔ (T)^[2*n] a.val = a.val
  rw [two_mul,iterate_add_apply,← (i.injective.comp c.injective |>.iterate n).eq_iff,
    reverse C I c i,a.property,eq_comm]

theorem even (free : ∀ x, C x ≠ x) (a : Leaf I) :
    Even (minimalPeriod (T) a.val) := by
  rcases Nat.even_or_odd (minimalPeriod (T) a.val) with ev|⟨n,h⟩
  · exact ev
  have eq := isPeriodicPt_minimalPeriod (T) a.val
  rw [h] at eq
  have e : (T)^[n] ((T) ((T)^[n] a.val)) = (T)^[n] (I ((T)^[n] a.val)) := by
    rw [reverse C I c i,a.property,← iterate_succ_apply' (T) n a.val,← iterate_add_apply,
      show n+(n+1) = 2*n+1 by omega]
    exact eq
  exact (free _ (i.injective ((i.injective.comp c.injective |>.iterate n) e))).elim

/-- A reduced alternating word traces an iterate or its reflection. -/
theorem index (a : Leaf I) {y : X} (path : Reach C I a.val y) :
    ∃ n : ℕ, (T)^[n] a.val = y ∨ I ((T)^[n] a.val) = y := by
  induction path with
  | refl => exact ⟨0,.inl rfl⟩
  | tail _ step ih =>
    obtain ⟨n,rfl|rfl⟩ := ih
    · rcases step with rfl|rfl
      · exact ⟨n+1,.inr (by rw [iterate_succ_apply',comp_apply,i])⟩
      exact ⟨n,.inr rfl⟩
    rcases step with rfl|rfl
    · cases n with
      | zero => exact ⟨1,.inr (by simp [i _,a.property])⟩
      | succ n => exact ⟨n,.inl (by rw [iterate_succ_apply',comp_apply,i,c])⟩
    exact ⟨n,.inl (i _).symm⟩

/-- Consequence of having two distinct reachable endpoints, with
no finiteness, freeness or chosen itinerary. -/
theorem half (a b : Leaf I) (ne : b ≠ a) (path : Reach C I a.val b.val) :
    ∃ n : ℕ, 0 < n ∧ 2*n = minimalPeriod (T) a.val ∧ (T)^[n] a.val = b.val := by
  obtain ⟨k,h⟩ := index C I c i a path
  have e := h.elim id (fun t => i.injective (t.trans b.property.symm))
  have nz {j : ℕ} (u : (T)^[j] a.val = b.val) : 0 < j :=
    Nat.pos_of_ne_zero fun t => ne (Subtype.ext (t ▸ u : (T)^[0] a.val = b.val).symm)
  have per {j : ℕ} (u : (T)^[j] a.val = b.val) : IsPeriodicPt (T) (2*j) a.val :=
    (fixed C I c i a j).mp (by rw [u,b.property])
  have pos := (per e).minimalPeriod_pos (Nat.mul_pos (by decide) (nz e))
  let n := k % minimalPeriod (T) a.val
  have t : (T)^[n] a.val = b.val :=
    ((isPeriodicPt_minimalPeriod _ _).iterate_mod_apply k).trans e
  exact ⟨n,nz t,Nat.eq_of_dvd_of_lt_two_mul (by have := nz t; omega)
    (per t).minimalPeriod_dvd (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ pos) (by decide)),t⟩

omit c i in
theorem reach (x : X) (n : ℕ) : Reach C I x ((T)^[n] x) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [iterate_succ_apply']
    have left : Reach C I x (C ((T)^[n] x)) := ih.tail (.inl rfl)
    exact left.tail (.inr rfl)

/-- A pointwise test, including nonperiodic paths and allowing both
involutions to have fixed points. -/
theorem criterion (a : Leaf I) :
    (∃! b : Leaf I, b ≠ a ∧ Reach C I a.val b.val) ↔
      0 < minimalPeriod (T) a.val ∧ Even (minimalPeriod (T) a.val) := by
  constructor
  · rintro ⟨b,⟨ne,path⟩,_⟩
    obtain ⟨n,pos,eq,_⟩ := half C I c i a b ne path
    exact ⟨by omega,⟨n,by omega⟩⟩
  rintro ⟨pos,n,e⟩
  have m : minimalPeriod (T) a.val = 2*n := by omega
  have fix := (fixed C I c i a n).mpr (m ▸ isPeriodicPt_minimalPeriod (T) a.val)
  refine ⟨⟨_,fix⟩,⟨fun t => ?_,reach C I _ _⟩,?_⟩
  · exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (n := n) (by omega)
      (by omega : n < minimalPeriod (T) a.val) (congrArg Subtype.val t)
  rintro b ⟨ne,path⟩
  obtain ⟨k,_,eq,step⟩ := half C I c i a b ne path
  exact Subtype.ext (show (T)^[n] a.val = b.val by rwa [show n = k by omega]).symm

theorem finite [Finite X] (free : ∀ x, C x ≠ x) : UniqueOther C I :=
  fun a => (criterion C I c i a).mpr ⟨minimalPeriod_pos_of_mem_periodicPts
    ((i.injective.comp c.injective).mem_periodicPts _), even C I c i free a⟩

end PairPeriod
end
end PolygonDissection.Research.RowGraph
