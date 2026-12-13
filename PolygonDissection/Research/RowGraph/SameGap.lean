import PolygonDissection.Research.RowGraph.SelfReturns

/-! # At equality a same-gap return consumes a unit of rank -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} (W : Wiring I) [Fintype I]

structure ReturnBounds : Prop where
  cost : W.sides true ≤ W.crossings + W.toll
  single : W.crossings = 1 → 0 < W.circuits
  twice : W.crossings = 2 → W.sides false = 2 + W.oddEnds false ∧ 2 ∣ W.sides false

end Wiring

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

local notation "M" => W.tally WalkData.marks
local notation "X" => W.crossings
local notation "C" => W.loops.card
local notation "L" => (W.sides false + W.sides true)
local notation "T" => W.toll
local notation "Y" => (W.oddEnds false + W.oddEnds true)
local notation "O" => W.oddCycles

variable {k : Bool} (ret : W.SelfReturns k)
include ret

theorem self_class {d} (fix : W.join d = d) (h : W.cut.cls d ∈ W.confined k) :
    W.cut.cls (W.across d) = W.cut.cls d := by
  let a : Leaf W.join := ⟨d,fix⟩
  let b : Leaf W.join := W.cut.other a
  have same : W.cut.cls b.val = W.cut.cls d := W.cut.cls_other a
  have color (x : Leaf W.join) (e : W.cut.cls x.val = W.cut.cls d) : W.kind x.val.1 = k := by
    by_contra n
    have p := (W.visit_iff _ _).mpr ⟨x.val,e,x.property,Bool.eq_not_of_ne n⟩
    exact (Nat.ne_of_gt p) ((W.in_confined _ _).mp h)
  have node : W.node b.val = W.node d := ret _ _ b.property fix (color b same) (color a rfl) same
  have bit : b.val.2 = !d.2 := by
    apply Bool.eq_not_of_ne
    intro e
    apply W.cut.other_ne a
    apply Subtype.ext
    exact (W.port_at b.val).symm.trans (by rw [node,e];exact W.port_at d)
  have e : b.val = W.across d := (W.port_at b.val).symm.trans (by rw [node,bit];rfl)
  exact e ▸ same

include o in
theorem self_bound (conn : W.Connected) (opp : W.Meets (!k)) :
    2 * (W.confined k).card + L ≤ M + 2 := by
  have missing : ∃ c, c ∉ W.confined k := by
    obtain ⟨c,v⟩ := opp
    exact ⟨c,mt (W.in_confined c k).mp (Nat.ne_of_gt v)⟩
  refine (W.single_pin o conn opp _ missing ?_).1
  intro i g h
  have t (b : Bool) : W.join (W.port i b) = W.port i b := (W.join_eq _).mpr (by rwa [Track.at_port])
  rcases h with h|h
  · have e := W.self_class ret (t true) h
    rw [Track.across_port] at e
    exact e.symm
  have e := W.self_class ret (t false) h
  rw [Track.across_port] at e
  exact e

omit ret
include o

theorem direct_return (irr : Irrational α) (conn : W.Connected) (both : W.Both)
    (eq : W.OneSided) (r : W.SelfReturns true) : W.ReturnBounds := by
  obtain ⟨min,str⟩ := W.minimum_cost o conn irr both.1
  have cap := W.closed_price
  have lim := W.returns_le o false
  have mod := W.marks_mod o
  have toll := W.toll_pos both
  unfold OneSided at eq
  have sat : 2 * C + L + 2*T = M + 2 := by omega
  have cost : W.sides true ≤ X + T := by
    have bound := W.self_bound o r conn both.1
    have := (W.counted o true).2
    omega
  refine ⟨cost,?_,?_⟩
  · intro one
    have t : T = 0 := if_neg fun h => by have := h.2;omega
    have unit := str sat (by omega)
    have z : 0 < O := by
      by_contra! no
      have := unit (by omega) true both.2
      omega
    unfold circuits
    omega
  intro two
  have t : T = 0 := if_neg fun h => by have := h.2;omega
  exact ⟨by omega,(W.loops_bound o conn both.1).2 (by omega) (by omega) irr false⟩

omit o
theorem return_bounds (o : W.Ordered α) (irr : Irrational α)
    (ret : W.SelfReturns true) {b} (both : (W.part b).Both) (eq : (W.part b).OneSided) :
    (W.part b).ReturnBounds :=
  (W.part b).direct_return (W.ordered_part b o) irr (W.connected_part b) both eq (ret.restrict b)

end Wiring

end
end PolygonDissection.Research.RowGraph
