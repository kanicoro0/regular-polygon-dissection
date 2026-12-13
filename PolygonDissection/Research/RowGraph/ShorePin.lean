import PolygonDissection.Research.RowGraph.ReturnCount

/-! # Pinning one gap or one shore -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

local notation "M" => W.tally WalkData.marks
local notation "L" => (W.sides false + W.sides true)
local notation "C" => W.loops.card

include o
theorem gap_hits {i} (g : W.gap i) {c} (hc : c = W.cut.cls (i,true) ∨
    c = W.cut.cls (W.next i,false)) : 0 < (W.record c).visits (W.kind i) := by
  apply (W.visit_iff _ _).mpr
  rcases hc with rfl|rfl
  · exact ⟨(i,true),rfl,(W.join_eq _).mpr g,rfl⟩
  exact ⟨(W.next i,false),rfl,(W.join_eq _).mpr (by simpa [Track.node] using g),o.shore i⟩

theorem gap_on {k} (m : W.Meets k) : (W.gaps k).Nonempty :=
  card_pos.mp ((W.gaps_card o k).symm ▸ (W.sees o k).mp m)

variable (conn : W.Connected)
include conn

/-- One grounded gap. Every self-return and every loop can be
tested against the cycle space of the original row graph. -/
theorem single_pin {k} (m : W.Meets k) (B : Finset F)
    (off : ∃ c, c ∉ B)
    (ret : ∀ i, W.gap i →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
      W.cut.cls (i,true) = W.cut.cls (W.next i,false)) :
    2 * B.card + L ≤ M + 2 ∧
    (2 * B.card + L = M + 2 →
      (∀ c ∈ B, (W.record c).marks % 2 = if (W.record c).Closed then 0 else 1) →
      Irrational α → ∀ j, 2 ∣ W.sides j) := by
  obtain ⟨i,h⟩ := W.gap_on o m
  have g := ((W.gaps_mem _ _).mp h).1
  have e := W.pinned_bound o conn {i} B (by simpa using g) (singleton_nonempty _) off
    (fun i t _ => ret i t)
  simp only [card_singleton,mul_one,add_assoc] at e
  exact ⟨e.1,fun sat parity irr j => (e.2 sat parity irr j).1⟩

/-- Equality at the ordinary cycle-rank bound with all closed
circuits even forces both shore counts to be even. -/
theorem loops_bound {k} (m : W.Meets k) :
    2 * C + L ≤ M + 2 ∧
    (2 * C + L = M + 2 → W.oddCycles = 0 → Irrational α → ∀ j, 2 ∣ W.sides j) := by
  have no (d) (f : W.join d = d) : W.cut.cls d ∉ W.loops :=
    fun l => (W.is_closed _).mp ((W.in_loops _).mp l) d rfl f
  obtain ⟨d,f,_⟩ := (W.meets_port _).mp m
  have e := W.single_pin o conn m W.loops ⟨_,no d f⟩ (by
    intro i g h
    rcases h with l|r
    · exact (no (i,true) ((W.join_eq _).mpr g) l).elim
    exact (no (W.next i,false) ((W.join_eq _).mpr (by simpa [Track.node] using g)) r).elim)
  exact ⟨e.1,fun sat z => e.2 sat fun c h => (W.closed_count.2 z c h).trans
    (if_pos ((W.in_loops c).mp h)).symm⟩

/-- Charge all returns to k at once, pinning all of its gaps. On
a pure shore we omit one test, the constant vector relation. -/
theorem shore_bound {k} (m : W.Meets k) :
    2 * C + L ≤ M + 2 * W.crossings + (if W.Meets (!k) then 0 else 2) ∧
    (2 * C + L = M + 2 * W.crossings + (if W.Meets (!k) then 0 else 2) →
      W.oddCycles = 0 → Irrational α → W.oddEnds k + W.crossings < W.sides k) := by
  let S := W.confined k
  obtain ⟨B,sub,off,size⟩ : ∃ B : Finset F, B ⊆ S ∧ (∃ c, c ∉ B) ∧
      2 * B.card + (if W.Meets (!k) then 0 else 2) = 2 * S.card := by
    by_cases n : W.Meets (!k)
    · obtain ⟨c,v⟩ := n
      exact ⟨S,Subset.rfl,⟨c,fun h => (Nat.ne_of_gt v) ((W.in_confined _ _).mp h)⟩,
        by rw [if_pos (show W.Meets (!k) from ⟨c,v⟩),add_zero]⟩
    obtain ⟨c,t⟩ := m
    have h : c ∈ S := (W.in_confined _ _).mpr (Nat.eq_zero_of_not_pos fun e => n ⟨c,e⟩)
    exact ⟨S.erase c,erase_subset _ _,⟨c,by simp⟩,
      by rw [if_neg n]; have := card_erase_add_one h; omega⟩
  have same : ∀ i, W.gap i → i ∉ W.gaps k →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
        W.cut.cls (i,true) = W.cut.cls (W.next i,false) := by
    intro i g n t
    have e : W.kind i = (!k) := by
      have h : W.kind i ≠ k := fun eq => n ((W.gaps_mem _ _).mpr ⟨g,eq⟩)
      exact Bool.eq_not_of_ne h
    have no (c) (m' : c ∈ B) (v : 0 < (W.record c).visits (W.kind i)) : False := by
      rw [e,(W.in_confined _ _).mp (sub m')] at v
      exact Nat.lt_irrefl _ v
    rcases t with t|t
    · exact (no _ t (W.gap_hits o g (.inl rfl))).elim
    exact (no _ t (W.gap_hits o g (.inr rfl))).elim
  obtain ⟨le,eq⟩ := W.pinned_bound o conn (W.gaps k) B (fun i h => ((W.gaps_mem _ _).mp h).1)
    (W.gap_on o m) off same
  have d := W.gaps_card o k
  have count := (W.counted o k).2
  unfold S at size
  refine ⟨by omega,?_⟩
  intro sat z irr
  obtain ⟨money,test⟩ := W.signs_count k
  by_contra! ne
  have full : W.oddEnds k + W.loops.card = (W.confined k).card := by omega
  exact (eq (by omega) (fun c h => test full z c (sub h)) irr k).2 m Subset.rfl

end Wiring

end
end PolygonDissection.Research.RowGraph
