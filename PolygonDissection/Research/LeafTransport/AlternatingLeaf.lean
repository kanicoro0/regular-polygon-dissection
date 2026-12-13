import Mathlib

/-!
# Evidence-carrying partner of a free edge

Research sketch (not imported by the library root).  For two involutions
`C` (fixed-point free) and `I` on a finite type, the partner of an
`I`-fixed point is reached by the explicit alternating iteration
`a, C a, I (C a), C (I (C a)), …` at its first odd `I`-fixed index.
This gives the same `UniqueOther` conclusion as the existing counting
route, but also the actual sequence of steps, hence the composite word.
-/

namespace PolygonDissection.Research.AlternatingLeaf

variable {X : Type*} (C I : X → X)

/-- `alt a n`: start at `a`, apply `C` at even steps and `I` at odd steps. -/
def alt (a : X) : ℕ → X
  | 0 => a
  | n + 1 => if n % 2 = 0 then C (alt a n) else I (alt a n)

/-- the step taken from index `n` to `n+1` -/
def stepAt (n : ℕ) : X → X := if n % 2 = 0 then C else I

theorem alt_succ (a : X) (n : ℕ) : alt C I a (n + 1) = stepAt C I n (alt C I a n) := by
  unfold stepAt; split_ifs with h <;> simp [alt, h]

theorem stepAt_involutive (hC : Function.Involutive C) (hI : Function.Involutive I)
    (n : ℕ) : Function.Involutive (stepAt C I n) := by
  unfold stepAt; split_ifs <;> assumption

theorem alt_two_mul (a : X) (k : ℕ) :
    alt C I a (2 * k) = (I ∘ C)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : alt C I a (2 * k + 1) = C (alt C I a (2 * k)) := by
      simp [alt, Nat.mul_mod_right]
    have h2 : alt C I a (2 * k + 2) = I (alt C I a (2 * k + 1)) := by
      simp [alt, Nat.add_mod, Nat.mul_mod_right]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, h2, h1, ih,
      Function.iterate_succ_apply']
    rfl

variable [Finite X]

/-- Some odd index is `I`-fixed. -/
theorem exists_odd_fixed (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) :
    ∃ m, m % 2 = 1 ∧ I (alt C I a m) = alt C I a m := by
  classical
  have hbij : Function.Bijective (I ∘ C) := (hI.bijective).comp hC.bijective
  let σ : Equiv.Perm X := Equiv.ofBijective _ hbij
  have hp : 0 < orderOf σ := orderOf_pos σ
  obtain ⟨p, hp'⟩ : ∃ p, orderOf σ = p + 1 := ⟨orderOf σ - 1, by omega⟩
  have hσ : ∀ k (x : X), (σ ^ k) x = (I ∘ C)^[k] x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih,
        Function.iterate_succ_apply']; rfl
  have hret : alt C I a (2 * (p + 1)) = a := by
    rw [alt_two_mul C I, ← hσ, ← hp', pow_orderOf_eq_one]; rfl
  refine ⟨2 * p + 1, by omega, ?_⟩
  have h2 : alt C I a (2 * p + 2) = I (alt C I a (2 * p + 1)) := by
    simp [alt, Nat.add_mod, Nat.mul_mod_right]
  have : alt C I a (2 * p + 1) = a := by
    have h := congrArg I (show alt C I a (2 * (p + 1)) = a from hret)
    rw [show 2 * (p + 1) = 2 * p + 2 by ring, h2, hI] at h
    rw [h, ha]
  rw [this, ha]

/-- The first odd `I`-fixed index. -/
noncomputable def hit (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) : ℕ := by
  classical
  exact Nat.find (exists_odd_fixed C I hC hI a ha)

theorem hit_spec (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) :
    hit C I hC hI a ha % 2 = 1 ∧
      I (alt C I a (hit C I hC hI a ha)) = alt C I a (hit C I hC hI a ha) := by
  classical
  exact Nat.find_spec (exists_odd_fixed C I hC hI a ha)

theorem hit_min (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) {k : ℕ} (hk : k < hit C I hC hI a ha) (hodd : k % 2 = 1) :
    I (alt C I a k) ≠ alt C I a k := by
  classical
  intro h
  exact Nat.find_min (exists_odd_fixed C I hC hI a ha) hk ⟨hodd, h⟩

/-- No `I`-fixed point strictly inside the iteration. -/
theorem interior_not_fixed (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) {k : ℕ} (h0 : 0 < k) (hk : k < hit C I hC hI a ha) :
    I (alt C I a k) ≠ alt C I a k := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
  · -- even `k`: the previous step was `I`
    intro hfix
    have hprev : alt C I a k = I (alt C I a (k - 1)) := by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      have : r % 2 = 1 := by omega
      simp [alt, this]
    have heq : alt C I a (k - 1) = alt C I a k := by
      have := congrArg I hprev; rw [hI] at this; rw [← this, hfix]
    apply hit_min C I hC hI a ha (show k - 1 < _ by omega) (by omega)
    rw [heq, hfix]
  · exact hit_min C I hC hI a ha hk (Nat.odd_iff.mp hodd)

omit [Finite X] in
/-- The iteration is symmetric about its midpoint if it returned to `a`. -/
theorem reflect (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (m : ℕ) (hm : m % 2 = 1) (hback : alt C I a m = a) :
    ∀ k ≤ m, alt C I a (m - k) = alt C I a k := by
  intro k
  induction k with
  | zero => intro _; simpa using hback
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    -- alt (m-k) = stepAt (m-k-1) (alt (m-k-1))
    have hs := alt_succ C I a (m - (k + 1))
    rw [show m - (k + 1) + 1 = m - k by omega] at hs
    have hpar : stepAt C I (m - (k + 1)) = stepAt C I k := by
      unfold stepAt
      have : (m - (k + 1)) % 2 = k % 2 := by omega
      rw [this]
    rw [hpar] at hs
    have := congrArg (stepAt C I k) hs
    rw [stepAt_involutive C I hC hI k] at this
    rw [← this, h1, ← alt_succ]

theorem hit_ne (hC : Function.Involutive C) (hfree : ∀ x, C x ≠ x)
    (hI : Function.Involutive I) (a : X) (ha : I a = a) :
    alt C I a (hit C I hC hI a ha) ≠ a := by
  intro hback
  set m := hit C I hC hI a ha with hmdef
  have hm := (hit_spec C I hC hI a ha).1
  set j := m / 2
  have hj : m = 2 * j + 1 := by omega
  have hr := reflect C I hC hI a m hm hback j (by omega)
  rw [show m - j = j + 1 by omega, alt_succ] at hr
  unfold stepAt at hr
  split_ifs at hr with hpar
  · exact hfree _ hr
  · have : j % 2 = 1 := by omega
    exact hit_min C I hC hI a ha (show j < m by omega) this hr

/-- Every point reachable by `C`/`I` steps from `a` occurs in the iteration. -/
theorem reach_mem (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) {b : X}
    (hr : Relation.ReflTransGen (fun x y => y = C x ∨ y = I x) a b) :
    ∃ k ≤ hit C I hC hI a ha, alt C I a k = b := by
  set m := hit C I hC hI a ha
  have hm := (hit_spec C I hC hI a ha)
  induction hr with
  | refl => exact ⟨0, Nat.zero_le _, rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨k, hk, rfl⟩ := ih
    have hnext : ∀ k, k < m → alt C I a (k + 1) = stepAt C I k (alt C I a k) :=
      fun k _ => alt_succ C I a k
    rcases hxy with rfl | rfl
    · -- apply C
      by_cases he : k % 2 = 0
      · refine ⟨k + 1, by omega, ?_⟩
        rw [alt_succ]; unfold stepAt; rw [if_pos he]
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        refine ⟨r, by omega, ?_⟩
        rw [alt_succ]; unfold stepAt
        have : r % 2 = 0 := by omega
        rw [if_pos this, hC]
    · -- apply I
      by_cases he : k % 2 = 1
      · by_cases hkm : k = m
        · subst hkm; exact ⟨m, le_rfl, hm.2.symm⟩
        · refine ⟨k + 1, by omega, ?_⟩
          rw [alt_succ]; unfold stepAt; rw [if_neg (by omega)]
      · by_cases hk0 : k = 0
        · subst hk0; exact ⟨0, Nat.zero_le _, by simp [alt, ha]⟩
        · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
          refine ⟨r, by omega, ?_⟩
          rw [alt_succ]; unfold stepAt
          rw [if_neg (by omega), hI]

/-- The explicit partner is the unique other reachable `I`-fixed point. -/
theorem unique_other (hC : Function.Involutive C)
    (hI : Function.Involutive I) (a : X) (ha : I a = a) {b : X} (hb : I b = b)
    (hr : Relation.ReflTransGen (fun x y => y = C x ∨ y = I x) a b) (hne : b ≠ a) :
    b = alt C I a (hit C I hC hI a ha) := by
  obtain ⟨k, hk, rfl⟩ := reach_mem C I hC hI a ha hr
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact absurd rfl hne
  · rcases lt_or_eq_of_le hk with hlt | rfl
    · exact absurd hb (interior_not_fixed C I hC hI a ha h0 hlt)
    · rfl

end PolygonDissection.Research.AlternatingLeaf

#print axioms PolygonDissection.Research.AlternatingLeaf.hit_ne
#print axioms PolygonDissection.Research.AlternatingLeaf.unique_other

