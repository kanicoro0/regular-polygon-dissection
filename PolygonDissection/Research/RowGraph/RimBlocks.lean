import PolygonDissection.Research.RowGraph.PathCosts

/-! # Restricting shore and parity conditions to one block -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

open Finset

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

def Separated := ∀ b, ¬ (W.part b).Both

theorem uncrossed (none : W.NoCrossing) (b : W.Block) : (W.part b).NoCrossing := by
  intro c
  rw [← W.record_piece]
  exact none _

theorem meets_iff (b : W.Block) (k : Bool) :
    (W.part b).Meets k ↔ ∃ d, W.block d.1 = b ∧ W.join d = d ∧ W.kind d.1 = k := by
  rw [meets_port]
  constructor
  · rintro ⟨d,h,e⟩
    exact ⟨W.includePort b d,d.1.property,by rw [← W.include_link,h],e⟩
  rintro ⟨d,h,j,e⟩
  refine ⟨(⟨d.1,h⟩,d.2),?_,e⟩
  apply W.include_inj b
  rw [W.include_link]
  exact j

theorem one_shore (sep : W.Separated) {d e : I × Bool} (fd : W.join d = d)
    (fe : W.join e = e) (same : W.block d.1 = W.block e.1) : W.kind d.1 = W.kind e.1 := by
  have ld := (W.meets_iff (W.block d.1) _).mpr ⟨d,rfl,fd,rfl⟩
  have le := (W.meets_iff (W.block d.1) _).mpr ⟨e,same.symm,fe,rfl⟩
  cases h : W.kind d.1 <;> cases i : W.kind e.1
  · rfl
  · exact (sep _ ⟨h ▸ ld,i ▸ le⟩).elim
  · exact (sep _ ⟨i ▸ le,h ▸ ld⟩).elim
  rfl

theorem clean_part {k : Bool} (zero : W.Clean k) (b : W.Block) : (W.part b).Clean k := by
  intro c
  rw [← W.record_piece]
  exact zero _

theorem even_part (none : W.EvenCycles) (b : W.Block) : (W.part b).EvenCycles := by
  intro c
  rw [← W.record_piece]
  exact none _

end Wiring

end
end PolygonDissection.Research.RowGraph
