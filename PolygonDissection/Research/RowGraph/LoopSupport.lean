import PolygonDissection.Research.RowGraph.TangentTurn

/-! # Supporting sides of a loop with monotone turns -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

namespace Aligned
variable {X : Type*} {m : ℕ} {σ : Perm X} [Fintype X] (cycle : σ.IsCycleOn (↑(univ : Finset X)))
    (card : Fintype.card X = m)
include cycle card
/-- Enumerating one face from any chosen side. -/
theorem orbit_bijective (x : X) : Function.Bijective (fun i : Fin m => (σ ^ i.val) x) := by
  rw [Fintype.bijective_iff_surjective_and_card, Fintype.card_fin]
  refine ⟨fun y => ?_,card.symm⟩
  obtain ⟨k,hk,e⟩ := cycle.exists_pow_eq (mem_univ x) (mem_univ y)
  rw [card_univ,card] at hk
  exact ⟨⟨k,hk⟩,e⟩

end Aligned

namespace Secant
open Aligned

/-- A closed chain turns clockwise once. The projection on a
left normal to its first side decreases, then increases. -/
theorem below_of_turns (h t l : ℕ → ℝ) (N : ℕ) (mono : Monotone t)
    (start : t 0 = 0) (last : t N = 2 * π) (close : h N = h 0)
    (pos : ∀ j, 0 ≤ l j)
    (step : ∀ j, h (j+1) - h j = -(l j * Real.sin (t j))) :
    ∀ j ≤ N, h j ≤ h 0 := by
  have down (j) (hj : t j ≤ π) : h j ≤ h 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have u := (mono j.le_succ).trans hj
      apply le_trans _ (ih u)
      rw [← sub_nonpos,step,neg_nonpos]
      exact mul_nonneg (pos _) (Real.sin_nonneg_of_nonneg_of_le_pi
        (start ▸ mono (Nat.zero_le j)) u)
  intro j hj
  rcases le_total (t j) π with d|a
  · exact down j d
  rw [← close]
  suffices ∀ k, j ≤ k → k ≤ N → h j ≤ h k from this N hj le_rfl
  intro k jk
  induction k, jk using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ k hk ih =>
    intro hi
    apply le_trans (ih (k.le_succ.trans hi))
    rw [← sub_nonneg,step,neg_nonneg]
    apply mul_nonpos_of_nonneg_of_nonpos (pos _)
    have i := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (a.trans (mono hk)))
      (show t k - π ≤ π by linarith [mono (k.le_succ.trans hi)])
    rwa [Real.sin_sub_pi,neg_nonneg] at i
/-- Support of a polygonal loop turning weakly clockwise exactly once.
Only nonzero steps are needed, including collinear subdivisions. -/
theorem loop_support {X : Type*} [Fintype X] {σ : Perm X} {p : X → ℂ}
    (cyc : σ.IsCycleOn (↑(univ : Finset X)))
    (ne : ∀ i, p (σ i) ≠ p i) (right : ∀ i, bend σ p i ≤ 0)
    (turn : ∑ i, bend σ p i = -(2 * π)) (x y : X) :
    (conj (p (σ x) - p x) * (p y - p x)).im ≤ 0 := by
  let N := Fintype.card X
  let i (j : ℕ) := (σ ^ j) x
  let e (j : ℕ) := p (σ (i j)) - p (i j)
  let b (k : X) := -bend σ p (σ k)
  let t (j : ℕ) := ∑ k ∈ Finset.range j, b (i k)
  let h (j : ℕ) := (conj (dir (e 0)) * (p (i j) - p x)).im
  have move (j) : i (j+1) = σ (i j) := by simp only [i,pow_succ',Perm.mul_apply]
  have zero : i 0 = x := by simp [i]
  have base : h 0 = 0 := by simp [h,zero]
  have close : h N = h 0 := by
    have endpt : i N = x := by simpa [N,i] using cyc.pow_card_apply (mem_univ x)
    simp [h,endpt,zero]
  have add (j) : t (j+1) = t j + b (i j) := sum_range_succ ..
  have mono : Monotone t := monotone_nat_of_le_succ fun j => by
    rw [add]; exact le_add_of_nonneg_right (neg_nonneg.mpr (right _))
  have turns : t N = 2 * π := by
    let u := Equiv.ofBijective _ (orbit_bijective cyc rfl x)
    rw [show t N = ∑ j : Fin N, b (u j) from
      (Fin.sum_univ_eq_sum_range (b ∘ i) N).symm,Equiv.sum_comp u]
    simp only [b,sum_neg_distrib,Equiv.sum_comp σ (bend σ p),turn,neg_neg]
  have d (j) : dir (e j) = conj (rot (t j)) * dir (e 0) := by
    induction j with
    | zero => simp [t]
    | succ j ih =>
      have a : swing (e j) (e (j+1)) = -b (i j) := by
        simp [b,bend,e,move]
      rw [dir_swing (u := e j) (sub_ne_zero.mpr (ne _)),a,rot_neg,ih,← mul_assoc,
        add,rot_add,map_mul,mul_comm (conj (rot (t j)))]
  have height (j) : h (j+1) - h j = -(‖e j‖ * Real.sin (t j)) := by
    simp only [h,← Complex.sub_im,← mul_sub,sub_sub_sub_cancel_right,move]
    change (conj (dir (e 0)) * e j).im = _
    nth_rw 1 [← norm_dir_mul (e j)]
    rw [d j,mul_left_comm,mul_left_comm (conj (dir (e 0))),
      unit_cancel (norm_dir _),mul_one,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.conj_im,im_rot,mul_neg]
  obtain ⟨j,lt,f⟩ := cyc.exists_pow_eq (mem_univ x) (mem_univ y)
  have sign := below_of_turns h t (fun k => ‖e k‖) N mono (by simp [t])
    turns close (fun _ => norm_nonneg _) height j (by simpa [N] using lt.le)
  rw [base,show h j = (conj (dir (e 0)) * (p y - p x)).im by rw [← f]] at sign
  rw [show p (σ x) - p x = (‖e 0‖ : ℂ) * dir (e 0) by rw [norm_dir_mul];rfl,
    map_mul,Complex.conj_ofReal,mul_assoc,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) sign

end Secant

end
end PolygonDissection.Research.RowGraph
