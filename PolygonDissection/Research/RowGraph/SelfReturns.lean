import PolygonDissection.Research.RowGraph.ShoreAccount

/-! # Restricting the same-gap condition to one block -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- If a path returns to this shore, its two ends belong to
the very same side. -/
def SelfReturns (k : Bool) := ∀ d e, W.join d = d → W.join e = e →
  W.kind d.1 = k → W.kind e.1 = k → W.cut.cls d = W.cut.cls e → W.node d = W.node e

omit [Fintype I] in
theorem SelfReturns.restrict {W : Wiring I} {k : Bool} (h : W.SelfReturns k) (b : W.Block) :
    (W.part b).SelfReturns k := by
  intro d e a t i j eq
  have n (z) : W.node (W.includePort b z) = ((W.part b).node z).val := by
    obtain ⟨u,v⟩ := z
    cases v <;> rfl
  have r := h (W.includePort b d) (W.includePort b e)
    (by rw [← W.include_link,a]) (by rw [← W.include_link,t]) i j
    (congrArg (W.pieceClass b) eq)
  rw [n,n] at r
  exact Subtype.ext r

end Wiring

end
end PolygonDissection.Research.RowGraph
