import PolygonDissection.Research.RowGraph.Wiring

/-! # Intrinsic path statistics

Both projections use the same unoriented path classes. A crossing
has weight one, an odd return or odd closed circuit has weight two.
These are twice the units in the row estimate. A closed circuit with
even mark count will be treated separately.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


open Finset

section
variable {X Y Z : Type*} [Fintype X] (f : X → Y)

/-- Sum a statistic over one fibre of a finite map. -/
def fibre (v : X → ℕ) (y : Y) := ∑ x ∈ univ.filter (fun x => f x = y), v x

theorem sum_fibre [Fintype Y] (v : X → ℕ) : ∑ y, fibre f v y = ∑ x, v x :=
  sum_fiberwise _ _ _

theorem fibre_comp [Fintype Y] (g : Y → Z) (v : X → ℕ) (z : Z) :
    fibre g (fibre f v) z = fibre (g ∘ f) v z := by
  conv_rhs =>
    unfold fibre
    rw [sum_filter,← sum_fibre f]
  rw [fibre,sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases hy : g y = z
  · rw [if_pos hy]
    apply sum_congr rfl
    intro x hx
    simp only [Function.comp_apply,(mem_filter.mp hx).2,if_pos hy]
  rw [if_neg hy]
  symm
  apply sum_eq_zero
  intro x hx
  simp only [Function.comp_apply,(mem_filter.mp hx).2,if_neg hy]

theorem in_fibre {x : X} {y : Y} (v : X → ℕ) (hx : f x = y) : v x ≤ fibre f v y :=
  single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,hx⟩)

theorem fibre_pos {y : Y} (v : X → ℕ) :
    0 < fibre f v y ↔ ∃ x, f x = y ∧ 0 < v x := by
  constructor
  · intro pos
    by_contra! none
    exact (Nat.ne_of_gt pos) (sum_eq_zero (fun x hx =>
      Nat.eq_zero_of_le_zero (none x (mem_filter.mp hx).2)))
  rintro ⟨x,e,h⟩
  exact h.trans_le (in_fibre f v e)

theorem fibre_mod {n : ℕ} {v w : X → ℕ} {y : Y}
    (e : ∀ x, f x = y → v x % n = w x % n) :
    fibre f v y % n = fibre f w y % n := by
  suffices ∀ s : Finset X, (∀ x ∈ s, f x = y) →
      (∑ x ∈ s, v x) ≡ (∑ x ∈ s, w x) [MOD n] from
    this _ (fun _ h => (mem_filter.mp h).2)
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s h ih =>
    intro ok
    rw [sum_insert h,sum_insert h]
    exact Nat.ModEq.add (e a (ok _ (mem_insert_self _ _))) (ih (fun x hx =>
      ok x (mem_insert_of_mem hx)))
end

/-- End counts and real straight junctions of a path or a closed circuit. -/
structure WalkData where
  visits : Bool → ℕ
  marks : ℕ

namespace WalkData
variable (d : WalkData)

def Closed := d.visits false = 0 ∧ d.visits true = 0
def Mixed := 0 < d.visits false ∧ 0 < d.visits true
def crosses := if d.Mixed then 1 else 0
def odd := if d.Mixed then 0 else d.marks % 2
def charge := d.crosses + 2 * d.odd

theorem parity (h : d.Closed ∨ d.visits false + d.visits true = 2) :
    d.visits false % 2 = d.crosses % 2 := by
  unfold crosses Mixed
  unfold Closed at h
  split <;> omega

theorem odd_eq (h : d.crosses = 0) : d.odd = d.marks % 2 := by
  simp [crosses] at h
  exact if_neg h

end WalkData

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

def record (c : W.cut.Class) : WalkData where
  visits k := fibre W.cut.cls (fun d => if W.join d = d ∧ W.kind d.1 = k then 1 else 0) c
  marks := fibre (fun i => W.cut.cls (i,true)) (fun i => if W.mark i then 1 else 0) c

theorem visit_iff (c : W.cut.Class) (k : Bool) :
    0 < (W.record c).visits k ↔ ∃ d, W.cut.cls d = c ∧ W.join d = d ∧ W.kind d.1 = k := by
  rw [record,fibre_pos]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  split <;> simp_all

theorem is_closed (c : W.cut.Class) :
    (W.record c).Closed ↔ ∀ d, W.cut.cls d = c → W.join d ≠ d := by
  have zero (x : ℕ) : x = 0 ↔ ¬0 < x := by omega
  simp only [WalkData.Closed,zero,W.visit_iff,not_exists,not_and]
  constructor
  · rintro ⟨a,b⟩ d e hd
    cases h : W.kind d.1
    · exact a d e hd h
    exact b d e hd h
  intro no
  exact ⟨fun d e j _ => no d e j,fun d e j _ => no d e j⟩

/-- A match joined locally at the very same ports is a
two-step closed circuit, independently of the row ordering. -/
theorem paired_closed {d} (h : W.join d = W.move d) :
    (W.record (W.cut.cls d)).Closed := by
  let p (x) := W.join x = W.move x
  have e (x) : p (W.move x) = p x := by
    unfold p
    rw [W.move_inv,W.join_inv.eq_iff]
    exact propext eq_comm
  have f (x) : p (W.join x) = p x := by
    unfold p
    rw [W.join_inv,← W.move_inv.eq_iff]
    exact propext eq_comm
  rw [W.is_closed]
  intro x hx j
  have q : p x = p d := (reach_invariant _ _ p e f ((W.cut.cls_eq _ _).mp hx)).symm
  exact W.move_ne x ((show p x from q.symm ▸ (show p d from h)).symm.trans j)

/-- The two fixed ports of an open path, counted with their actual
shores. A path from a corner to itself still has two distinct ends. -/
theorem visits_pair (a : Leaf W.join) (k : Bool) :
    (W.record (W.cut.cls a.val)).visits k =
      (if W.kind a.val.1 = k then 1 else 0) +
      (if W.kind (W.cut.other a).val.1 = k then 1 else 0) := by
  let b := W.cut.other a
  have ne : b.val ≠ a.val := fun e => W.cut.other_ne a (Subtype.ext e)
  have iff' (d) : W.cut.cls d = W.cut.cls a.val ∧ W.join d = d ↔
      d = a.val ∨ d = b.val := by
    constructor
    · rintro ⟨hd,j⟩
      exact ((W.cut.leaf_class a ⟨d,j⟩).mp hd.symm).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl|rfl)
    · exact ⟨rfl,a.property⟩
    exact ⟨W.cut.cls_other _,b.property⟩
  let f (x : I × Bool) := if W.kind x.1 = k then 1 else 0
  have sum (x) : (∑ d, if d = x then f d else 0) = f x := by simp
  change fibre _ _ _ = f a.val + f b.val
  rw [← sum a.val,← sum b.val,← sum_add_distrib,fibre,sum_filter]
  apply sum_congr rfl
  intro d _
  dsimp only
  simp only [← ite_and,← and_assoc,iff']
  by_cases h : d = a.val
  · simp [f,h,ne.symm]
  by_cases t : d = b.val <;> simp [h,t,ne,f]

theorem visit_count (c : W.cut.Class) : (W.record c).Closed ∨
    (W.record c).visits false + (W.record c).visits true = 2 := by
  by_cases e : (W.record c).Closed
  · exact .inl e
  rw [W.is_closed] at e
  push_neg at e
  obtain ⟨d,rfl,j⟩ := e
  right
  let a : Leaf W.join := ⟨d,j⟩
  change (W.record (W.cut.cls a.val)).visits false + (W.record (W.cut.cls a.val)).visits true = _
  rw [W.visits_pair,W.visits_pair]
  cases W.kind a.val.1 <;> cases W.kind (W.cut.other a).val.1 <;> decide

theorem total_marks [Fintype W.cut.Class] :
    ∑ c, (W.record c).marks = ∑ i, if W.mark i then 1 else 0 := sum_fibre _ _

def tally (f : WalkData → ℕ) := ∑ c, f (W.record c)

structure Pays : Prop where
  bound : W.tally WalkData.charge ≤ 2 * W.tally WalkData.marks
  extra : (∀ c, (W.record c).Closed → (W.record c).odd = 0) →
    (∃ c, (W.record c).Closed) →
    W.tally WalkData.charge + 4 ≤ 2 * W.tally WalkData.marks
  tight : (∀ c, (W.record c).odd = 0) →
    W.tally WalkData.charge = 2 * W.tally WalkData.marks →
    4 ∣ W.tally (fun d => d.visits false)

/-- No odd return on this shore. Closed circuits are not counted here. -/
def Clean (k : Bool) : Prop := ∀ c, 0 < (W.record c).visits k → (W.record c).odd = 0

def EvenCycles : Prop := ∀ c, (W.record c).Closed → (W.record c).odd = 0

def NoCrossing := ∀ c, (W.record c).crosses = 0
def Meets (k : Bool) := ∃ c, 0 < (W.record c).visits k
def Both := W.Meets false ∧ W.Meets true
def Loop := ∃ c, (W.record c).Closed

theorem meets_port (k : Bool) :
    W.Meets k ↔ ∃ d, W.join d = d ∧ W.kind d.1 = k := by
  simp only [Meets,visit_iff]
  constructor
  · rintro ⟨_,d,_,h⟩
    exact ⟨d,h⟩
  rintro ⟨d,h⟩
  exact ⟨_,d,rfl,h⟩

end Wiring

end
end PolygonDissection.Research.RowGraph
