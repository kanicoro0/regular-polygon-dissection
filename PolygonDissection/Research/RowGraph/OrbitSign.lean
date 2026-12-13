import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Signs of return permutations with labelled orbits -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators
noncomputable section

variable {X Y : Type*} [Fintype X]

/-- A permutation cannot have just one exceptional arrow between
different colours. -/
theorem complete_colour (g : Perm X) (f : X → Y) (x : X)
    (good : ∀ z ≠ x, f (g z) = f z) : ∀ z, f (g z) = f z := by
  intro z
  by_cases e : z = x
  · subst z
    let m (u : X) := if f u = f x then 1 else (0:ℕ)
    have s := Equiv.sum_comp g m
    have t := sum_congr (s₁ := univ.erase x) rfl (f := fun y => m (g y)) (g := m)
      (fun y h => by dsimp only [m];rw [good y (mem_erase.mp h).1])
    rw [← sum_erase_add _ _ (mem_univ x),← sum_erase_add _ m (mem_univ x),t] at s
    have := Nat.add_left_cancel s
    by_contra n
    simp [m,n] at this
  exact good z e

variable [DecidableEq X]

/-- Fixed points are allowed. Each pair in the support reverses sign. -/
theorem sign_pairing (g : Perm X) (inv : Function.Involutive g) :
    sign g = (-1 : ℤˣ)^(g.support.card / 2) := by
  have e : g ^ 2 = 1 := Equiv.ext fun x => inv x
  have ct : g.cycleType = Multiset.replicate g.cycleType.card 2 := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl,fun n hn => ?_⟩
    exact le_antisymm (Nat.le_of_dvd (by decide)
      ((dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one e))) (two_le_of_mem_cycleType hn)
  have s := g.sum_cycleType
  rw [ct,Multiset.sum_replicate,smul_eq_mul] at s
  rw [sign_of_cycleType,sum_cycleType,← s,Nat.mul_div_cancel _ two_pos,pow_add,mul_comm _ 2,pow_mul,
    pow_two,Int.units_mul_self,one_pow,one_mul]

variable [DecidableEq Y]

/-- Count a permutation by labels on *all* its orbits. Mathlib's
`cycleType` does not count fixed points, which contribute twice. -/
theorem sign_by_colour (g : Perm X) (f : X → Y)
    (h : ∀ x y, f x = f y ↔ g.SameCycle x y) :
    Perm.sign g = (-1 : ℤˣ) ^ (Fintype.card X + (univ.image f).card) := by
  have nonempty (c) (e : c ∈ g.cycleFactorsFinset) :=
    (mem_cycleFactorsFinset_iff.mp e).1.nonempty_support
  choose u hu using nonempty
  have moved (c) (e : c ∈ g.cycleFactorsFinset) : u c e ∈ g.support :=
    mem_cycleFactorsFinset_support_le e (hu _ _)
  have large : g.cycleFactorsFinset.card = (g.support.image f).card := by
    apply card_bij (fun c e => f (u c e))
    · exact fun c e => mem_image_of_mem _ (moved c e)
    · intro c e d t eq
      exact (cycle_is_cycleOf (hu c e) e).trans
        (((h _ _).mp eq).cycleOf_eq.trans (cycle_is_cycleOf (hu d t) t).symm)
    intro y m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    have hc := cycleOf_mem_cycleFactorsFinset_iff.mpr hx
    exact ⟨_,hc,(h _ _).mpr ((sameCycle_iff_cycleOf_eq_of_mem_support (moved _ hc) hx).mpr
      (cycle_is_cycleOf (hu _ hc) hc).symm)⟩
  have small : (g.supportᶜ.image f).card = g.supportᶜ.card :=
    card_image_of_injOn fun x hx y _ e =>
      ((h _ _).mp e).eq_of_left (not_mem_support.mp (mem_compl.mp hx))
  have parts : (univ.image f).card = (g.support.image f).card + (g.supportᶜ.image f).card := by
    rw [← union_compl g.support, image_union, card_union_of_disjoint]
    rw [disjoint_left]
    intro y l r
    obtain ⟨a,ha,rfl⟩ := mem_image.mp l
    obtain ⟨b,hb,e⟩ := mem_image.mp r
    exact mem_compl.mp hb ((((h _ _).mp e).mem_support_iff).mpr ha)
  have count : g.cycleType.card = g.cycleFactorsFinset.card := by
    rw [cycleType_def,Multiset.card_map]; rfl
  rw [sign_of_cycleType,sum_cycleType,count,parts,← large,small,
    show Fintype.card X + (g.cycleFactorsFinset.card + g.supportᶜ.card) =
      g.support.card + g.cycleFactorsFinset.card + 2 * g.supportᶜ.card by
        have := card_add_card_compl g.support; omega,
    pow_add _ _ (2 * _),pow_mul,pow_two,Int.units_mul_self,one_pow,mul_one]

/-- Close the return map `g` with the single cycle `σ` around the rim.
If `f` indexes the resulting circuits, exactly one sign is removed. -/
theorem return_sign (σ g : Perm X) (f : X → Y) (x : X)
    (cyc : σ.IsCycleOn (↑(univ : Finset X)))
    (orbits : ∀ a b, f a = f b ↔ (σ * g).SameCycle a b) :
    Perm.sign g = (-1 : ℤˣ) ^ ((univ.image f).card + 1) := by
  have base := sign_by_colour σ (fun _ => ()) (fun a b =>
    ⟨fun _ => cyc.2 (mem_univ _) (mem_univ _),fun _ => rfl⟩)
  rw [image_const (univ_nonempty_iff.mpr ⟨x⟩),card_singleton] at base
  have h := sign_by_colour (σ * g) f orbits
  rw [map_mul,base,pow_add,pow_add, mul_assoc] at h
  have e := mul_left_cancel h
  rw [pow_add,← e,mul_assoc,pow_one, mul_comm (Perm.sign _),
    ← mul_assoc,Int.units_mul_self,one_mul]

omit [DecidableEq X] in
theorem constant_fibre (f : X → Y) (k : ℕ)
    (size : ∀ x, (univ.filter fun y => f y = f x).card = k) :
    (univ.image f).card * k = Fintype.card X := by
  have e := card_eq_sum_card_image f univ
  rw [card_univ,sum_congr rfl (g := fun _ => k) (by
    intro i m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact size x),sum_const,smul_eq_mul] at e
  exact e.symm

end
end PolygonDissection.Research.RowGraph
