import PolygonDissection.Research.RowGraph.Wiring

/-! # The two occurrences of a band, their rows and their common length -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


abbrev Cycles {I : Type*} (σ : Perm I) := Quotient (SameCycle.setoid σ)
def cycle {I : Type*} (σ : Perm I) : I → Cycles σ := Quotient.mk _

theorem cycle_eq {I : Type*} (σ : Perm I) (i j) :
    cycle σ i = cycle σ j ↔ σ.SameCycle i j := Quotient.eq

theorem cycle_iff {I : Type*} [Finite I] (σ : Perm I) (i j) :
    cycle σ i = cycle σ j ↔ Relation.EqvGen (fun x y => σ x = y) i j := by
  rw [cycle_eq]
  constructor
  · intro s
    exact along_cycle s (P := Relation.EqvGen (fun x y => σ x = y) i) (.refl _)
      (fun k _ h => .trans _ _ _ h (.rel _ _ rfl))
  intro e
  induction e with
  | rel x y h => rw [← h]; exact sameCycle_apply_right.mpr .rfl
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- Number a component's matched pairs, remembering their two distinct
occurrences. -/
structure Bands {I : Type*} (W : Wiring I) (E : Type*) where
  pos : Occ E ≃ I
  pair : ∀ i, pos (mate i) = W.swap (pos i)

universe u

theorem Wiring.number {I : Type u} [Finite I] (W : Wiring I) :
    ∃ E : Type u, Finite E ∧ Nonempty (Bands W E) := by
  obtain ⟨E,fin,g,eq⟩ := enumerate W.swap W.swap_inv W.swap_ne
  exact ⟨E,fin,⟨⟨g,eq⟩⟩⟩

namespace Bands
variable {I E : Type*} [Finite I] {W : Wiring I} (g : Bands W E)

def row (i : Occ E) := cycle W.next (g.pos i)

variable {α : ℝ}

def length (e : E) := W.len (g.pos (e,false))

omit [Finite I] in
theorem length_eq (i : Occ E) : W.len (g.pos i) = g.length i.1 := by
  rcases i with ⟨e,b⟩
  cases b
  · rfl
  change W.len (g.pos (mate (e,false))) = _
  rw [g.pair,W.iso]; rfl

omit [Finite I] in
theorem length_pos (e : E) (o : W.Ordered α) : 0 < g.length e :=
  abs_pos.mpr (sub_ne_zero.mpr (o.size _).symm)

end Bands

end
end PolygonDissection.Research.RowGraph
