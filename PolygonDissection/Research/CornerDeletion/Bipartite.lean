import PolygonDissection.Research.CornerDeletion.Corners

/-! # From positive angles in a bipartite multigraph to signed corner balances

`side x = false` designates the first shore. All incidences of an edge
have the same weight. The numbers 1 and 2 denote a straight and a full
angle respectively. No part of the model fixes the number of pieces. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafComponentBalance LeafTreeSupport LeafVDComponent
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype E]
variable (u v : E → V) (w : E → ℝ)

/-- Uncentered sum of the angles of true piece corners at a position. -/
def angleSum (x : V) : ℝ := ∑ e, if incident u v x e then w e else 0

variable (side : V → Bool) (P Q : Finset V) (turn : V → ℝ)

/-- The local geometric input. The definition neither constructs a
dissection nor assumes it can be recovered from the graph. -/
structure BipartiteAngles : Prop where
  srcSide : ∀ e, side (u e) = false
  dstSide : ∀ e, side (v e) = true
  left : ∀ x ∈ P, side x = false
  right : ∀ x ∈ Q, side x = true
  positive : ∀ e, 0 < w e
  convex : ∀ x, x ∈ P ∨ x ∈ Q → 0 ≤ turn x ∧ turn x < 1
  corner : ∀ x, x ∈ P ∨ x ∈ Q → angleSum u v w x = 1 - turn x
  other : ∀ x ∉ P, x ∉ Q → angleSum u v w x = 1 ∨ angleSum u v w x = 2

variable {u v w side P Q turn}

namespace BipartiteAngles

variable (h : BipartiteAngles u v w side P Q turn)
include h

theorem demand_eq (x : V) :
    demand u v w x = if side x then -angleSum u v w x else angleSum u v w x := by
  unfold demand angleSum
  cases hx : side x
  · simp only [Bool.false_eq_true,if_false]
    apply Finset.sum_congr rfl
    intro e _
    have ne : v e ≠ x := fun eq => Bool.noConfusion ((h.dstSide e).symm.trans ((congrArg side eq).trans hx))
    simp [incident,ne]
  · rw [if_pos rfl,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have ne : u e ≠ x := fun eq => Bool.noConfusion ((h.srcSide e).symm.trans ((congrArg side eq).trans hx))
    simp [incident,ne]

theorem balance : CornerBalance u v P Q w turn where
  disjoint := Finset.disjoint_left.mpr fun x hp hq => Bool.noConfusion ((h.left x hp).symm.trans (h.right x hq))
  away := fun e he => Bool.noConfusion ((h.left _ he).symm.trans (h.dstSide e))
  positive := fun e _ => h.positive e
  interior := fun x hx => (h.convex x (.inl hx)).2
  convex := fun x hx => (h.convex x (.inr hx)).1
  first := by
    intro x hp
    simp [h.demand_eq,h.left x hp,h.corner x (.inl hp)]
  second := by
    intro x hq
    simp [h.demand_eq,h.right x hq,h.corner x (.inr hq)]
  ordinary := by
    intro x hp hq
    obtain ⟨z,hz⟩ : ∃ z : ℤ, angleSum u v w x = (z : ℝ) := by
      rcases h.other x hp hq with one|two
      · exact ⟨1,by simpa using one⟩
      · exact ⟨2,by simpa using two⟩
    rw [h.demand_eq,hz]
    cases side x
    · exact ⟨z,rfl⟩
    · exact ⟨-z,(Int.cast_neg z).symm⟩

/-- The other direction uses the same edge occurrences and angles. -/
theorem swap : BipartiteAngles v u w (fun x => !side x) Q P turn := by
  have eq (x) : angleSum v u w x = angleSum u v w x := by
    apply Finset.sum_congr rfl
    intro e _
    unfold incident
    split_ifs <;> first | rfl | tauto
  exact {
    srcSide := fun e => by simp [h.dstSide]
    dstSide := fun e => by simp [h.srcSide]
    left := fun x hx => by simp [h.right x hx]
    right := fun x hx => by simp [h.left x hx]
    positive := h.positive
    convex := fun x hx => h.convex x hx.symm
    corner := fun x hx => (eq x).trans (h.corner x hx.symm)
    other := fun x hq hp => by rw [eq]; exact h.other x hp hq }

end BipartiteAngles

variable [Fintype V]

/-- A vertex set viewed on the actual component, without choosing new names. -/
def onComponent (u v : E → V) (r : V) (A : Finset V) : Finset (CV u v r) :=
  Finset.univ.filter (fun x => x.val ∈ A)

omit [Fintype E] in
@[simp] theorem mem_onComponent (r : V) (x : CV u v r) (A : Finset V) :
    x ∈ onComponent u v r A ↔ x.val ∈ A := by simp [onComponent]

/-- Local data pass to every original component, with the old incidence
weights. This reuses the same restriction maps as the geometric VD graph. -/
theorem CornerBalance.restrict (h : CornerBalance u v P Q w turn) (r : V) :
    CornerBalance (src u v r) (dst u v r) (onComponent u v r P) (onComponent u v r Q)
      (fun e => w e.val) (fun x => turn x.val) where
  disjoint := Finset.disjoint_left.mpr fun _ hp hq => Finset.disjoint_left.mp h.disjoint
    ((mem_onComponent ..).mp hp) ((mem_onComponent ..).mp hq)
  away := fun e he => h.away e.val ((mem_onComponent ..).mp he)
  positive := fun e he => h.positive e.val ((mem_onComponent ..).mp he)
  interior := fun x hx => h.interior x.val ((mem_onComponent ..).mp hx)
  convex := fun x hx => h.convex x.val ((mem_onComponent ..).mp hx)
  first := fun x hx => (LeafComponentRestriction.demand_restrict u v r w x).trans
    (h.first x.val ((mem_onComponent ..).mp hx))
  second := fun x hx => (LeafComponentRestriction.demand_restrict u v r w x).trans
    (h.second x.val ((mem_onComponent ..).mp hx))
  ordinary := by
    intro x hp hq
    rw [LeafComponentRestriction.demand_restrict]
    exact h.ordinary x.val (mt (mem_onComponent ..).mpr hp) (mt (mem_onComponent ..).mpr hq)

omit [Fintype V] [Fintype E] in
theorem component_meets (u v : E → V) (r : V) (D : Finset (CV u v r)) (pos : D.Nonempty) :
    MeetsEveryComponent (src u v r) (dst u v r) D := by
  apply meets_of_connected _ _ _ pos
  intro x y
  exact (Relation.ReflTransGen.symmetric (adj_symm _ _) (connected u v r x)).trans (connected u v r y)

end
end PolygonDissection.Research.CornerDeletion
