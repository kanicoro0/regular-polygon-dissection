import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # A discrete Stokes identity on the triangle of chords

Suppose A i j measures a change along side j as seen from vertex i,
setting the two incident entries to zero. Away from adjacent sides
the two first differences agree. Sum their discrepancy over one
triangle of the matrix, with the cycle cut at any chosen base point.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators
noncomputable section

variable {X : Type*} [Fintype X] {σ : Perm X}
    (cyc : σ.IsCycleOn (↑(univ : Finset X))) (b : X)
include cyc

/-- Number a cycle starting at b. -/
theorem numbering :
    ∃ r : X → ℕ, Function.Injective r ∧ r b = 0 ∧
      (∀ x, σ x = b → r x + 1 = Fintype.card X) ∧
      (∀ x, σ x ≠ b → r (σ x) = r x + 1) ∧ ∀ x, r x < Fintype.card X := by
  choose r small pow using fun x : X => cyc.exists_pow_eq (mem_univ b) (mem_univ x)
  have value {n : ℕ} (hn : n < (univ : Finset X).card) : r ((σ ^ n) b) = n := by
    have h := (cyc.pow_apply_eq_pow_apply (mem_univ b)).mp (pow ((σ ^ n) b))
    unfold Nat.ModEq at h
    exact (Nat.mod_eq_of_lt (small _)).symm.trans (h.trans (Nat.mod_eq_of_lt hn))
  have h (x) : (σ ^ (r x + 1)) b = σ x := by rw [pow_succ',mul_apply,pow]
  have pos := card_pos.mpr (show (univ : Finset X).Nonempty from ⟨b,mem_univ _⟩)
  refine ⟨r,fun x y e => (pow x).symm.trans (by rw [e,pow]),by simpa using value pos,?_,?_,?_⟩
  · intro x eq
    have := Nat.le_of_dvd (Nat.succ_pos _) ((cyc.pow_apply_eq (mem_univ b)).mp ((h x).trans eq))
    rw [← card_univ]
    exact le_antisymm (small x) this
  · intro x ne
    rw [← h x]
    apply value
    exact lt_of_le_of_ne (small x) (fun e => ne ((h x).symm.trans (e ▸ cyc.pow_card_apply (mem_univ b))))
  simpa using small

/-- A skew sign matrix of the linear order obtained by cutting
the cycle. Only its values along the diagonal bands matter. -/
theorem cut_sign (ne : ∀ i, σ i ≠ i) :
    ∃ k : X → X → ℝ, (∀ i j, k i j = -k j i) ∧
      (∀ i, k i (σ i) = if σ i = b then -1 else 1) ∧
      ∀ i j, i ≠ j → i ≠ σ j → k i j - k (σ.symm i) j = if i = b then 2 else 0 := by
  obtain ⟨r,inj,rb,last,step,small⟩ := numbering cyc b
  let k (i j : X) : ℝ := if r i < r j then 1 else if r j < r i then -1 else 0
  refine ⟨k,fun i j => ?_,fun i => ?_,fun i j a c => ?_⟩
  · rcases lt_trichotomy (r i) (r j) with lt|eq|gt
    · simp [k,lt,lt.asymm]
    · simp [k,eq]
    simp [k,gt,gt.asymm]
  · by_cases e : σ i = b
    · have z := inj.ne (ne i)
      rw [e] at z
      have v : r b < r i := by omega
      simp [k,e,v,v.asymm]
    simp [k,e,step i e]
  · have u := inj.ne a
    have v := inj.ne (show σ.symm i ≠ j from mt σ.symm_apply_eq.mp c)
    have t := σ.apply_symm_apply i
    by_cases e : i = b
    · have l := last (σ.symm i) (t.trans e)
      have := small j
      have hi : r i < r j := by rw [e,rb] at u ⊢; omega
      have hj : r j < r (σ.symm i) := by omega
      unfold k
      rw [if_pos hi,if_neg hj.asymm,if_pos hj,if_pos e,sub_neg_eq_add,one_add_one_eq_two]
    have h := step (σ.symm i) (by rwa [t])
    rw [t] at h
    simp only [k,if_neg e,show (r i < r j) = (r (σ.symm i) < r j) from propext (by omega),
      show (r j < r i) = (r j < r (σ.symm i)) from propext (by omega),sub_self]

omit cyc in
theorem skew_sum (k a : X → X → ℝ) (skew : ∀ i j, k i j = -k j i)
    (sym : ∀ i j, a i j = a j i) : ∑ i, ∑ j, k i j * a i j = 0 := by
  have h : ∑ i, ∑ j, k i j * a i j = -(∑ i, ∑ j, k i j * a i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      by rw [skew j i,sym j i,neg_mul]
  linarith

/-- Sum of the turns at the vertices from a single fan of angles. -/
theorem chord_sum (ne : ∀ i, σ i ≠ i) (A : X → X → ℝ) (t : X → ℝ)
    (zero : ∀ i, A i i = 0) (step : ∀ i, A (σ i) i = 0)
    (sym : ∀ i j, A i j - A (σ i) j - (if σ i = j then t j else 0) =
      A j i - A (σ j) i - (if σ j = i then t i else 0)) :
    ∑ i, t i = 2 * (t b + ∑ j, A b j) := by
  obtain ⟨k,anti,edge,cut⟩ := cut_sign cyc b ne
  have s := skew_sum k _ anti sym
  simp only [mul_sub,sum_sub_distrib] at s
  have h : (∑ i, ∑ j, k i j * A i j) - (∑ i, ∑ j, k i j * A (σ i) j) =
      2 * ∑ j, A b j := by
    rw [← Equiv.sum_comp σ.symm (fun i => ∑ j, k i j * A (σ i) j)]
    simp only [Equiv.apply_symm_apply,← sum_sub_distrib,← sub_mul]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    refine Eq.trans ?_ (show (∑ i, if i = b then 2*A i j else 0) = _ by simp)
    apply sum_congr rfl
    intro i _
    by_cases a : i = j
    · simp [a,zero]
    by_cases c : i = σ j
    · simp [c,step]
    rw [cut i j a c,ite_mul,zero_mul]
  have g (i) : (∑ j, k i j * (if σ i = j then t j else 0)) =
      t (σ i) - (if σ i = b then 2*t b else 0) := by
    simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,edge]
    split
    · next e => rw [e];linarith
    simp
  rw [h,sum_congr rfl (fun i _ => g i)] at s
  rw [sum_sub_distrib,Equiv.sum_comp,Equiv.sum_comp σ (fun i => if i = b then 2*t b else 0)] at s
  simp only [sum_ite_eq',mem_univ,if_true] at s
  linarith

end
end PolygonDissection.Research.RowGraph.Secant
