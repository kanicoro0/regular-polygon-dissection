import Mathlib.Data.Fintype.Card

/-! # Exhaustion on a three-element type -/
namespace PolygonDissection.Research.RowGraph
open Finset
open scoped Classical

variable {X : Type*} [Fintype X]

theorem three_exhaust (size : Fintype.card X = 3) {s t u : X}
    (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) (v : X) :
    v = s ∨ v = t ∨ v = u := by
  have h : ({s,t,u} : Finset X) = univ :=
    eq_univ_of_card _ (by simp [size,st,su,tu])
  simpa only [mem_insert,mem_singleton] using
    (show v ∈ ({s,t,u} : Finset X) by rw [h]; exact mem_univ _)

/-- Complete an ordered pair in a three-element set. -/
theorem third_of_three (size : Fintype.card X = 3) {s t : X} (n : s ≠ t) :
    ∃ u, s ≠ u ∧ t ≠ u ∧ ∀ v, v = s ∨ v = t ∨ v = u := by
  obtain ⟨u,_,h⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({s,t} : Finset X).card < univ.card by simp [n,size])
  simp only [mem_insert,mem_singleton,not_or] at h
  exact ⟨u,(Ne.symm h.1),(Ne.symm h.2),three_exhaust size n (Ne.symm h.1) (Ne.symm h.2)⟩

end PolygonDissection.Research.RowGraph
