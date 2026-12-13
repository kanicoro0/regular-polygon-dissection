import PolygonDissection.ReducedIncidence
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

/-! The existing AngleFlowBridge integer-flow results, extracted
verbatim to avoid importing finite classification and Foundations.
Names and proof bodies are unchanged. Unbuilt integration candidate. -/
noncomputable section
open scoped BigOperators

namespace PolygonDissection.AngleFlowBridge
open ReducedIncidence

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- Casting an integer edge flow commutes with reduced incidence. -/
theorem boundary_int_cast (r : V) (u v : E → V) (z : E → ℤ)
    (a : {b : V // b ≠ r}) :
    boundary (K := ℝ) r u v (fun e => (z e : ℝ)) a =
      (boundary (K := ℤ) r u v z a : ℝ) := by
  rw [boundary_apply,boundary_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : u e = a.val <;> by_cases hv : v e = a.val <;> simp [hu,hv]

/-- Every integral reduced vertex demand on a connected graph has an
integral edge solution, even if the given solution was over the reals. -/
theorem integral_lift (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (b : {a : V // a ≠ r} → ℤ) (x : E → ℝ)
    (hx : ∀ a, boundary r u v x a = (b a : ℝ)) :
    ∃ z : E → ℤ, boundary (K := ℝ) r u v
      (fun e => x e - (z e : ℝ)) = 0 := by
  obtain ⟨z,hz⟩ := surjective_boundary (K := ℤ) r u v hconn b
  refine ⟨z,?_⟩
  have he : (fun e => x e - (z e : ℝ)) =
      x - (fun e => (z e : ℝ)) := rfl
  rw [he, map_sub]
  funext a
  simp only [Pi.sub_apply, Pi.zero_apply]
  rw [hx, boundary_int_cast, hz, sub_self]

/-- In a connected component of cycle rank zero the real solution is
the integer solution. No bridge cut or simple path is needed. -/
theorem forest_integral (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (htree : Fintype.card E + 1 = Fintype.card V)
    (b : {a : V // a ≠ r} → ℤ) (x : E → ℝ)
    (hx : ∀ a, boundary r u v x a = (b a : ℝ)) :
    ∃ z : E → ℤ, ∀ e, x e = (z e : ℝ) := by
  obtain ⟨z,hz⟩ := integral_lift r u v hconn b x hx
  have hd := kernel_dimension (K := ℝ) r u v hconn
  have hc := root_card r
  have h0 : Module.finrank ℝ (LinearMap.ker (boundary (K := ℝ) r u v)) = 0 := by
    omega
  have hk : (LinearMap.ker (boundary (K := ℝ) r u v)) = ⊥ :=
    Submodule.finrank_eq_zero.mp h0
  have hm : (fun e => x e - (z e : ℝ)) ∈
      (LinearMap.ker (boundary (K := ℝ) r u v)) := LinearMap.mem_ker.mpr hz
  rw [hk, Submodule.mem_bot] at hm
  refine ⟨z,fun e => ?_⟩
  exact sub_eq_zero.mp (congrFun hm e)

end PolygonDissection.AngleFlowBridge
