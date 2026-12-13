import PolygonDissection.LeafComponentBalance

/-! Restriction of incidence sums to one actual VD component.
The ambient edge labels and angle weights are unchanged. In particular
parallel corner occurrences are not contracted or merged. -/
namespace PolygonDissection.LeafComponentRestriction
open scoped BigOperators
open LeafVDComponent LeafComponentBalance
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (u v : E → V) (r : V)
variable [Fintype (CV u v r)] [Fintype (CE u v r)]

theorem no_incidence_outside (x : CV u v r) (e : E)
    (he : ¬ Connected u v r (u e)) :
    u e ≠ x.val ∧ v e ≠ x.val := by
  constructor
  · intro h
    exact he (h.symm ▸ x.property)
  · intro h
    exact he ((edge_connected_iff u v r e).mpr (h.symm ▸ x.property))

/-- The generic finite sum restriction is used for angle weights,
degrees, and any other vertex-local contribution. -/
theorem sum_restrict {M : Type*} [AddCommMonoid M] (g : E → M)
    (hz : ∀ e, ¬ Connected u v r (u e) → g e = 0) :
    (∑ e : CE u v r, g e.val) = ∑ e : E, g e := by
  classical
  let S := (Finset.univ : Finset E).filter
    (fun e => Connected u v r (u e))
  have hS : ∀ e : E, e ∈ S ↔ Connected u v r (u e) := by
    intro e
    simp [S]
  have heq : (∑ e : CE u v r, g e.val) = ∑ e ∈ S, g e := by
    symm
    apply Finset.sum_bij (fun e he => (⟨e,(hS e).mp he⟩ : CE u v r))
    · intro e he
      exact Finset.mem_univ _
    · intro a ha b hb hab
      exact congrArg Subtype.val hab
    · intro e _
      exact ⟨e.val,(hS e.val).mpr e.property,Subtype.ext rfl⟩
    · intro e he
      rfl
  rw [heq]
  apply Finset.sum_subset (Finset.subset_univ S)
  intro e _ he
  exact hz e (fun h => he ((hS e).mpr h))

theorem demand_restrict (w : E → ℝ) (x : CV u v r) :
    demand (src u v r) (dst u v r) (fun e => w e.val) x =
      demand u v w x.val := by
  classical
  unfold demand
  calc
    _ = ∑ e : CE u v r, ((if u e.val = x.val then w e.val else 0) -
        (if v e.val = x.val then w e.val else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      simp [src,dst,Subtype.ext_iff]
    _ = _ := sum_restrict u v r
      (fun e => (if u e = x.val then w e else 0) - (if v e = x.val then w e else 0))
      (fun e he => by
        obtain ⟨hu,hv⟩ := no_incidence_outside u v r x e he
        simp [hu,hv])

theorem degree_restrict (x : CV u v r) :
    LeafTreeSupport.degree (src u v r) (dst u v r) x =
      LeafTreeSupport.degree u v x.val := by
  classical
  unfold LeafTreeSupport.degree
  calc
    _ = ∑ e : CE u v r, ((if u e.val = x.val then (1:ℕ) else 0) +
        (if v e.val = x.val then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      simp [src,dst,Subtype.ext_iff]
    _ = _ := sum_restrict u v r
      (fun e => (if u e = x.val then (1 : ℕ) else 0) + (if v e = x.val then 1 else 0))
      (fun e he => by
        obtain ⟨hu,hv⟩ := no_incidence_outside u v r x e he
        simp [hu,hv])

/-- One global local-demand equation gives the integer balance and
the rank equation in the actual component, with the same rank as
used in the return obstruction. -/
theorem component_supply (w : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v w x = (b x : ℝ)) :
    (∑ x : CV u v r, b x.val) = 0 ∧
    2*(rank u v r : ℤ) =
      2+∑ x : CV u v r, ((LeafTreeSupport.degree u v x.val : ℤ)-2) := by
  classical
  have hbal := demand_sum (src u v r) (dst u v r) (fun e => w e.val)
  simp_rw [demand_restrict,hb] at hbal
  have hsum : (∑ x : CV u v r, b x.val) = 0 := by exact_mod_cast hbal
  refine ⟨hsum,?_⟩
  have hc := ReducedIncidence.connected_edge_lower_bound (K := ℚ)
    (base u v r) (src u v r) (dst u v r) (connected u v r)
  have he := degree_excess_sum (src u v r) (dst u v r)
  simp_rw [degree_restrict] at he
  unfold rank
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,he]
  omega

/-- Pass to important vertices by deleting zero contributions,
not by contracting the actual graph or changing its cycle rank. -/
theorem compact_component_supply {B : Type*} [Fintype B]
    (ι : B → CV u v r) (hι : Function.Injective ι)
    (w : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v w x = (b x : ℝ))
    (hz : ∀ x : CV u v r, (¬ ∃ i, ι i = x) →
      b x.val = 0 ∧ LeafTreeSupport.degree u v x.val = 2) :
    (∑ i, b (ι i).val) = 0 ∧
    2*(rank u v r : ℤ) =
      2+∑ i, ((LeafTreeSupport.degree u v (ι i).val : ℤ)-2) := by
  have h := component_supply u v r w b hb
  constructor
  · rw [sum_on_important ι hι (fun x => b x.val)
      (fun x hx => (hz x hx).1)]
    exact h.1
  · rw [sum_on_important ι hι (fun x => (LeafTreeSupport.degree u v x.val : ℤ)-2)
      (fun x hx => by dsimp only; rw [(hz x hx).2]; decide)]
    exact h.2

end
end PolygonDissection.LeafComponentRestriction
