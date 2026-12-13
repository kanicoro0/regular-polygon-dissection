import Mathlib.Data.Real.Basic
import PolygonDissection.LeafVDComponentBase
import PolygonDissection.LeafTreeSupport

/-! Degree and signed angle conservation in each actual VD component.
The real angle weight lives on a congruent corner pair (one edge).
The signed sum cancels by incidence, regardless of its real value.
The important-vertex restriction only deletes zero contributions. -/
namespace PolygonDissection.LeafComponentBalance
open scoped BigOperators
open LeafVDComponent
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (u v : E → V)

def demand (w : E → ℝ) (x : V) : ℝ := by
  classical
  exact ∑ e, ((if u e = x then w e else 0) -
    (if v e = x then w e else 0))

theorem demand_sum (w : E → ℝ) : ∑ x, demand u v w x = 0 := by
  classical
  unfold demand
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_sub_distrib]
  have hu : (∑ x : V, if u e = x then w e else 0) = w e := by
    rw [Finset.sum_eq_single (u e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hv : (∑ x : V, if v e = x then w e else 0) = w e := by
    rw [Finset.sum_eq_single (v e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [hu,hv,sub_self]

theorem degree_excess_sum :
    (∑ x : V, ((LeafTreeSupport.degree u v x : ℤ)-2)) =
      2*(Fintype.card E : ℤ)-2*(Fintype.card V : ℤ) := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ x : V, (LeafTreeSupport.degree u v x : ℤ)) =
      2*(Fintype.card E : ℤ) := by
    exact_mod_cast LeafTreeSupport.degree_sum u v
  rw [h]
  simp [mul_comm]

/-- This is independent of the actual values of the piece angles.
Only signed corner sums and degree excess enter the compact condition. -/
theorem component_equations (r : V)
    (hc : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) r x)
    (w : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v w x = (b x : ℝ)) :
    ∃ beta : ℕ, (∑ x, b x) = 0 ∧
      2*(beta : ℤ) = 2+∑ x, ((LeafTreeSupport.degree u v x : ℤ)-2) := by
  classical
  have hn : Fintype.card V ≤ Fintype.card E + 1 :=
    ReducedIncidence.connected_edge_lower_bound (K := ℚ) r u v hc
  refine ⟨Fintype.card E + 1 - Fintype.card V,?_,?_⟩
  · have h := demand_sum u v w
    simp_rw [hb] at h
    exact_mod_cast h
  · rw [degree_excess_sum]
    omega

/-- Deleting zero entries from a finite component preserves both
balance and degree excess. This handles ordinary (2,0) vertices
without contracting an actual VD edge or reconstructing paths. -/
theorem sum_on_important {B : Type*} [Fintype B]
    (ι : B → V) (hι : Function.Injective ι) (g : V → ℤ)
    (hz : ∀ x, (¬ ∃ b, ι b = x) → g x = 0) :
    ∑ b, g (ι b) = ∑ x, g x := by
  classical
  let T := (Finset.univ : Finset B).image ι
  have hi : (∑ x ∈ T, g x) = ∑ b, g (ι b) := by
    unfold T
    apply Finset.sum_image
    intro a _ b _ h
    exact hι h
  rw [← hi]
  apply Finset.sum_subset (Finset.subset_univ T)
  intro x _ hx
  apply hz x
  rintro ⟨b,rfl⟩
  exact hx (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)

theorem compressed_equations {B : Type*} [Fintype B]
    (ι : B → V) (hι : Function.Injective ι)
    (w : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v w x = (b x : ℝ))
    (hzero : ∀ x, (¬ ∃ z, ι z = x) →
      b x = 0 ∧ LeafTreeSupport.degree u v x = 2)
    (r : V) (hc : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) r x) :
    (∑ z, b (ι z)) = 0 ∧
    2*((Fintype.card E + 1 - Fintype.card V : ℕ) : ℤ) =
      2+∑ z, ((LeafTreeSupport.degree u v (ι z) : ℤ)-2) := by
  classical
  have hn := ReducedIncidence.connected_edge_lower_bound (K := ℚ) r u v hc
  have hbal := demand_sum u v w
  simp_rw [hb] at hbal
  have hz : (∑ x, b x) = 0 := by exact_mod_cast hbal
  constructor
  · rw [sum_on_important ι hι b (fun x hx => (hzero x hx).1),hz]
  · rw [sum_on_important ι hι (fun x => (LeafTreeSupport.degree u v x : ℤ)-2)
      (fun x hx => by dsimp only; rw [(hzero x hx).2]; decide),degree_excess_sum]
    omega

/-- Corner divisibility is a consequence of one balance equation.
Other vertex contributions are integer multiples of 6. -/
theorem corner_counts (t s : ℕ) (k : ℤ)
    (ht : t ≤ 3) (h : 2*(t : ℤ)-3*(s : ℤ)+6*k = 0) :
    (t = 0 ∨ t = 3) ∧ s % 2 = 0 := by omega

end
end PolygonDissection.LeafComponentBalance
