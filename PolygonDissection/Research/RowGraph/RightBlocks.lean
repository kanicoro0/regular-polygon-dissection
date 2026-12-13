import PolygonDissection.Research.RowGraph.TotalEstimate

/-! # Two singleton rows and a closed odd circuit on an even rim -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- An odd side total with at most two marks leaves exactly one
mark. This argument counts the remaining rows all at once. -/
theorem single_odd {X : Type*} {s : Finset X} (f g : X → ℕ)
    (le : ∑ i ∈ s, f i ≤ 2) (odd : (∑ i ∈ s, g i) % 2 = 1)
    (same : ∀ i ∈ s, f i % 2 = g i % 2) :
    ∃ j ∈ s, f j = 1 ∧ ∀ i ∈ s, i ≠ j → f i = 0 := by
  have a : (∑ i ∈ s, f i) % 2 = 1 := by
    rw [← odd,Finset.sum_nat_mod,Finset.sum_nat_mod s 2 g]
    exact congrArg (· % 2) (sum_congr rfl same)
  obtain ⟨j,m,h⟩ : ∃ j ∈ s, 0 < f j := by
    by_contra n
    push_neg at n
    have t := sum_eq_zero (s := s) (f := f) (fun i hi => Nat.eq_zero_of_le_zero (n i hi))
    omega
  have e := sum_erase_add s f m
  exact ⟨j,m,by omega,fun i p n => (sum_eq_zero_iff.mp
    (show ∑ z ∈ s.erase j, f z = 0 by omega) i (mem_erase.mpr ⟨n,p⟩))⟩

variable (h : ∀ b, (W.part b).Bounds) (paid : W.total = W.tally WalkData.marks)
    (y : W.oddEnds true = 0) (u : W.crossings + W.taxes = 1)
    (v : W.reserve ≤ 2) (ev : 2 ∣ W.sides true)

theorem paid_right (b) (n : ¬(W.part b).Meets false)
    (t : (W.part b).bill = (W.part b).tally WalkData.marks) (y : (W.part b).oddEnds true = 0) :
    (W.part b).circuits = (W.part b).tally WalkData.marks := by
  have a := (W.part b).pure_count (fun m => n m.1)
  rw [bill,a.1,a.2,(W.part b).no_ends n,y] at t
  omega

include h paid y u v ev in
theorem right_blocks (f : W.Block) (mix : (W.part f).Both) :
    (W.part f).sides true = 1 ∧
    (∀ b, (W.part b).Meets false ∨ (W.part b).Meets true) ∧
    0 < W.oddCycles ∧
    ∃ g ≠ f, ¬ (W.part g).Meets false ∧ (W.part g).sides true = 1 ∧
      ∀ b, b ≠ f → b ≠ g → (W.part b).Meets true → (W.part b).tally WalkData.marks = 0 := by
  have zero (b) : (W.part b).oddEnds true = 0 :=
    sum_eq_zero_iff.mp ((W.sum_odd_ends true).trans y) _ (mem_univ b)
  let k (b) := (W.part b).crossings + (W.part b).toll
  have t : 1 ≤ k f := (W.part f).toll_pos mix
  have s := sum_erase_add _ k (mem_univ f)
  rw [show ∑ i, k i = 1 from (W.sum_mix h).trans u] at s
  have single := (h f).one_side mix (W.paid h paid f) (zero f) (show k f = 1 by omega)
  let A := univ.erase f
  let L (b) := (W.part b).sides true
  let q (b) := if (W.part b).Meets false then 0 else (W.part b).circuits
  have le : ∑ b ∈ A, q b ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => Nat.zero_le _)).trans
      ((sum_le_sum (s := univ) (f := q) (g := fun b => (W.part b).circuits)
        (fun _ _ => by dsimp only [q];split <;> omega)).trans v)
  have odd : (∑ b ∈ A, L b) % 2 = 1 := by
    have sub := sum_erase_add _ L (mem_univ f)
    rw [show L f = 1 from single,show ∑ b, L b = W.sides true from W.sum_sides h true] at sub
    unfold A;omega
  have right (b) (n : ¬(W.part b).Meets false) : q b = (W.part b).tally WalkData.marks :=
    (if_neg n).trans (W.paid_right b n (W.paid h paid b) (zero b))
  have pure (b) (m : b ∈ A) (p : (W.part b).Meets true) : ¬ (W.part b).Meets false := by
    intro l
    have a : 1 ≤ k b := (W.part b).toll_pos ⟨l,p⟩
    have b := single_le_sum (f := k) (s := A) (fun _ _ => Nat.zero_le _) m
    unfold A at b
    omega
  have parity (b) (m : b ∈ A) : q b % 2 = L b % 2 := by
    by_cases p : (W.part b).Meets false
    · have z : L b = 0 := Nat.eq_zero_of_not_pos (fun t => pure b m ((h b).rim _ |>.mpr t) p)
      simp [q,p,z]
    have z : (W.part b).sides false = 0 := Nat.eq_zero_of_not_pos (mt ((h b).rim _).mpr p)
    rw [right b p,(h b).parity,z,zero_add]
  obtain ⟨g,m,unit,nil⟩ := single_odd q L le odd parity
  have one (b) (e : b ∈ A) : q b ≤ 1 := by
    by_cases n : b = g
    · rw [n,unit]
    rw [nil b e n];omega
  have outer (b) : (W.part b).Meets false ∨ (W.part b).Meets true := by
    by_cases b' : b = f
    · exact .inl (b'.symm ▸ mix.1)
    by_contra nn
    push_neg at nn
    have low := (h b).inside nn.1 nn.2
    rw [← right _ nn.1] at low
    have := one b (mem_erase.mpr ⟨b',mem_univ b⟩)
    omega
  have n : ¬ (W.part g).Meets false := fun p => by simp [q,p] at unit
  obtain ⟨l,o⟩ := (h g).singleton n ((outer g).resolve_left n) ((right _ n).symm.trans unit) (zero g)
  have e : 0 < W.oddCycles := by
    rw [← W.sum_odd_cycles]
    exact o.trans_le (single_le_sum (f := fun j => (W.part j).oddCycles)
      (fun _ _ => Nat.zero_le _) (mem_univ _))
  refine ⟨single,outer,e,g,(mem_erase.mp m).1,n,l,?_⟩
  intro b bf bg hb
  have mem : b ∈ A := mem_erase.mpr ⟨bf,mem_univ b⟩
  exact (right b (pure _ mem hb)).symm.trans (nil _ mem bg)

end Wiring

end
end PolygonDissection.Research.RowGraph
