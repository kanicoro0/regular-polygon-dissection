import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Algebraic part of local ray-parity constancy.
Only the vertices on the ray's original vertical line can change their
step bits. At such a vertex the incident edge sign is determined by that
vertex, even if other vertices have the same horizontal coordinate.
The geometric sign and neighborhood construction is a separate obligation. -/

open scoped BigOperators
namespace PolygonDissection.RayParityAlgebra

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Full (not root-deleted) incidence; use subtraction, which equals
addition over ZMod 2. Parallel edges and loops are counted by occurrence. -/
def incidence (u v : E → V) (w : E → ZMod 2) (a : V) : ZMod 2 :=
  ∑ e, w e * ((if v e = a then 1 else 0) - (if u e = a then 1 else 0))

theorem sum_vertex_incidence (u v : E → V) (w : E → ZMod 2)
    (f : V → ZMod 2) :
    (∑ a, f a * incidence u v w a) =
      ∑ e, w e * (f (v e) - f (u e)) := by
  classical
  unfold incidence
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    (∑ a, f a * (w e * ((if v e = a then 1 else 0) -
        (if u e = a then 1 else 0)))) =
        ∑ a, w e * ((if v e = a then f a else 0) -
          (if u e = a then f a else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> ring
    _ = w e * (f (v e) - f (u e)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [eq_comm]

/-- The omitted root coordinate follows from the other incidence
coordinates. This is the bridge to the reduced incidence kernel. -/
theorem incidence_root_zero (u v : E → V) (w : E → ZMod 2)
    (r : V) (h : ∀ a, a ≠ r → incidence u v w a = 0) :
    incidence u v w r = 0 := by
  classical
  have ht : (∑ a, incidence u v w a) = 0 := by
    simpa using sum_vertex_incidence u v w (fun _ => (1 : ZMod 2))
  have hs : (∑ a, incidence u v w a) = incidence u v w r := by
    apply Finset.sum_eq_single r
    · intro a _ ha
      exact h a ha
    · simp
  exact hs.symm.trans ht

/-- Endpoint signs only need to agree at vertices where the step bit
changes. This avoids any distinct-horizontal-coordinate requirement. -/
theorem local_change_zero (u v : E → V) (w k : E → ZMod 2)
    (x g : V → ZMod 2) (heven : ∀ a, incidence u v w a = 0)
    (hu : ∀ e, x (u e) ≠ 0 → k e = g (u e))
    (hv : ∀ e, x (v e) ≠ 0 → k e = g (v e)) :
    (∑ e, w e * k e * (x (v e) - x (u e))) = 0 := by
  calc
    (∑ e, w e * k e * (x (v e) - x (u e))) =
        ∑ e, w e * (g (v e) * x (v e) - g (u e) * x (u e)) := by
      apply Finset.sum_congr rfl
      intro e _
      have h₁ : k e * x (u e) = g (u e) * x (u e) := by
        by_cases h : x (u e) = 0
        · simp [h]
        · rw [hu e h]
      have h₂ : k e * x (v e) = g (v e) * x (v e) := by
        by_cases h : x (v e) = 0
        · simp [h]
        · rw [hv e h]
      rw [mul_assoc, mul_sub, h₁, h₂]
    _ = ∑ a, (g a * x a) * incidence u v w a :=
      (sum_vertex_incidence u v w (fun a => g a * x a)).symm
    _ = 0 := by simp [heven]

/-- Compare the two positions directly using the same fixed sign k for
each edge. No enumeration of which vertices switch is needed. -/
theorem local_value_eq (u v : E → V) (w k : E → ZMod 2)
    (L₀ L₁ g : V → ZMod 2) (heven : ∀ a, incidence u v w a = 0)
    (hu : ∀ e, L₁ (u e) ≠ L₀ (u e) → k e = g (u e))
    (hv : ∀ e, L₁ (v e) ≠ L₀ (v e) → k e = g (v e)) :
    (∑ e, w e * k e * (L₁ (v e) - L₁ (u e))) =
      ∑ e, w e * k e * (L₀ (v e) - L₀ (u e)) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ e, (w e * k e * (L₁ (v e) - L₁ (u e)) -
        w e * k e * (L₀ (v e) - L₀ (u e)))) =
      ∑ e, w e * k e *
        ((L₁ (v e) - L₀ (v e)) - (L₁ (u e) - L₀ (u e))) := by
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 0 := local_change_zero u v w k (fun a => L₁ a - L₀ a) g heven
      (fun e h => hu e (fun eq => h (sub_eq_zero.mpr eq)))
      (fun e h => hv e (fun eq => h (sub_eq_zero.mpr eq)))

end PolygonDissection.RayParityAlgebra

