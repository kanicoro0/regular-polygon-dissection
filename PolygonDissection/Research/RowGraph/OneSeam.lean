import PolygonDissection.Research.RowGraph.RightBlocks
import PolygonDissection.Research.RowGraph.ShoreAccount
import PolygonDissection.Research.RowGraph.Passage

/-! # Closed circuits on rows split exactly once -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

theorem mark_count : W.tally WalkData.marks = (univ.filter W.mark).card := by
  rw [tally,W.total_marks,sum_boole,Nat.cast_id]

theorem class_marks (c) : (W.record c).marks =
    ((univ.filter W.mark).filter fun i => W.cut.cls (i,true) = c).card := by
  simp only [record,fibre,sum_boole,Nat.cast_id,filter_filter]
  congr 1
  ext
  simp [and_comm]

omit [Fintype I] in
theorem other_end {i} (m : W.mark i) :
    W.cut.cls (W.next i,false) = W.cut.cls (i,true) := W.class_step m.2

/-- If each interval has an exposed end, any closed circuit consists
of *all* unexposed ports. In particular there can be only one.
No length ratio, prescribed number of rows or common shore is needed. -/
theorem closed_iff_unexposed {α : ℝ} (o : W.Ordered α) (conn : W.Connected)
    (ex : ∀ i, W.Exposed i) {c} (cl : (W.record c).Closed) (d : I × Bool) :
    W.cut.cls d = c ↔ W.join d ≠ d := by
  have free := (W.is_closed _).mp cl
  let p (i : I) := ∃ b, W.cut.cls (i,b) = c
  have atPort (i b) (h : W.join (i,b) ≠ (i,b)) : p i ↔ W.cut.cls (i,b) = c := by
    refine ⟨fun ⟨a,e⟩ => ?_,fun t => ⟨_,t⟩⟩
    obtain ⟨t,g⟩ := ex i
    have ne : b ≠ t := by rintro rfl; exact h g
    have na : a ≠ t := by rintro rfl; exact free _ e g
    rwa [Bool.eq_not_of_ne ne,← Bool.eq_not_of_ne na]
  have step (i) (m : ¬ W.gap i) : p i = p (W.next i) := by
    have h : W.join (W.next i,false) ≠ (W.next i,false) := by
      rw [Ne,W.join_eq]
      change ¬W.gap (W.next.symm (W.next i))
      rwa [Equiv.symm_apply_apply]
    rw [propext (atPort i true (mt (W.join_eq _).mp m)),propext (atPort _ _ h),W.class_step m]
  have go (i) : p i → p (W.swap i) := fun ⟨b,h⟩ => ⟨_,(W.cut.cls_move (i,b)).trans h⟩
  obtain ⟨⟨x,k⟩,e⟩ := W.cut.cls_onto c
  refine ⟨free d,fun h => (atPort d.1 d.2 h).mp ?_⟩
  rw [← W.constant conn p (W.unbroken o p step) (fun i =>
    propext ⟨go _,fun t => W.swap_inv i ▸ go _ t⟩) x d.1]
  exact ⟨k,e⟩

/-- A local criterion for a closed circuit. With an exposed port on
every interval and at least one internal connection, it suffices to
check whether each paired port is exposed at the same time. -/
theorem loop_iff_exposure {α : ℝ} (o : W.Ordered α) (conn : W.Connected)
    (ex : ∀ i, W.Exposed i) (internal : ∃ d, W.join d ≠ d) :
    W.Loop ↔ ∀ d, W.join (W.move d) = W.move d ↔ W.join d = d := by
  constructor
  · rintro ⟨c,t⟩ d
    have port := W.closed_iff_unexposed o conn ex t
    exact not_iff_not.mp ((port _).symm.trans
      ((iff_of_eq (congrArg (· = c) (W.cut.cls_move d))).trans (port d)))
  obtain ⟨d,h⟩ := internal
  intro m
  let p x := W.join x = x
  have fix (x) : p (W.join x) = p x := propext W.join_inv.injective.eq_iff
  refine ⟨_,(W.is_closed (W.cut.cls d)).mpr (fun x e f => h ?_)⟩
  exact Eq.mp (reach_invariant _ _ p (fun x => propext (m x)) fix ((W.cut.cls_eq _ _).mp e.symm)) f

/-- The unique closed circuit in such a component contains every
mark, even when the two exteriors are both present. -/
theorem exposed_parity {α : ℝ} (o : W.Ordered α) (conn : W.Connected)
    (ex : ∀ i, W.Exposed i) (loop : W.Loop) :
    W.oddCycles = W.tally WalkData.marks % 2 := by
  obtain ⟨c,t⟩ := loop
  have port := W.closed_iff_unexposed o conn ex t
  have all (i) (m : W.mark i) := (port (i,true)).mpr (mt (W.join_eq _).mp m.2)
  have nc : (W.record c).crosses = 0 := if_neg (fun h => h.1.ne' t.1)
  rw [oddCycles,tally,sum_eq_single c]
  · rw [if_pos t,WalkData.odd_eq _ nc,W.mark_count,W.class_marks,
      filter_true_of_mem (fun i m => all i (mem_filter.mp m).2)]
  · intro i _ n
    apply if_neg
    intro h
    obtain ⟨d,rfl⟩ := W.cut.cls_onto i
    exact n ((port d).mpr ((W.is_closed _).mp h d rfl))
  exact fun n => (n (mem_univ _)).elim

variable {α : ℝ} (o : W.Ordered α) {k : Bool} (sp : W.AllSplit k)
    (off : ¬W.Meets (!k)) (paid : W.sides k = W.tally WalkData.marks)
include o sp off paid

theorem exposed_split (i) : W.Exposed i := by
  by_cases h : W.join (i,false) = (i,false)
  · exact ⟨_,h⟩
  exact ⟨_,(W.split_ends o sp off paid i).2.1.mpr h⟩

/-- Every interval has just one unexposed end. A closed circuit
therefore propagates across both the row and the interval pairing,
whatever the reversal bits. This holds for any number of rows. -/
theorem closed_split (conn : W.Connected) {c} (cl : (W.record c).Closed) :
    ∀ i, W.mark i → W.cut.cls (i,true) = c := by
  exact fun i m => (W.closed_iff_unexposed o conn (W.exposed_split o sp off paid) cl _).mpr (mt (W.join_eq _).mp m.2)

/-- If there is a closed circuit, its odd count is precisely the
parity of the number of sides. -/
theorem closed_odd_count (conn : W.Connected) (loop : W.Loop) :
    W.oddCycles = W.sides k % 2 := by
  rw [paid,W.exposed_parity o conn (W.exposed_split o sp off paid) loop]

/-- A single split side with reversed pairing closes at its mark. -/
theorem single_closed (one : W.sides k = 1) (rev : ∀ i, W.flip i = true) : W.Loop := by
  have count : (univ.filter W.mark).card = 1 := (W.mark_count.symm.trans paid.symm).trans one
  obtain ⟨i,h⟩ := card_eq_one.mp count
  have mi : W.mark i := (mem_filter.mp (show i ∈ _ from h.symm ▸ mem_singleton_self i)).2
  have only (j) (mj : W.mark j) : j = i := mem_singleton.mp
    (h ▸ (show j ∈ univ.filter W.mark from mem_filter.mpr ⟨mem_univ _,mj⟩))
  have g : W.gap (W.swap i) := by
    apply (W.split_rows o sp off paid (W.swap i)).2.1.resolve_right
    exact fun m => W.swap_ne i (only _ m)
  have e := only _ (sp _ g (W.split_rows o sp off paid _).1)
  have t : W.swap i = W.next i := by
    exact (W.split_rows o sp off paid (W.swap i)).2.2.symm.trans (congrArg W.next e)
  refine ⟨_,W.paired_closed (d := (i,true)) ?_⟩
  rw [show W.join (i,true) = W.join (W.port i true) from rfl,W.join_port,if_neg mi.2]
  simp [Track.port,move,rev,t]

omit o sp off paid
variable (split : W.AllSplit true)
variable (h : ∀ b, (W.part b).Bounds)
include h

theorem right_limit (mix : ¬W.Separated) (size : W.sides true = 3) :
    (∑ b ∈ W.rightOnly, (W.part b).sides true) ≤ 2 := by
  obtain ⟨b,t⟩ := not_forall.mp mix
  have m := not_not.mp t
  have e := sum_sdiff (f := fun j => (W.part j).sides true) (subset_univ W.leftBlocks)
  rw [W.sum_sides h,size] at e
  have pos := ((h b).rim _).mp m.2
  have k := single_le_sum (f := fun j => (W.part j).sides true)
    (fun _ _ => Nat.zero_le _) (W.in_left.mpr m.1)
  have d : 0 < ∑ j ∈ W.leftBlocks, (W.part j).sides true := pos.trans_le k
  exact Nat.le_of_lt_succ ((lt_add_of_pos_right _ d).trans_eq e)

include o split

/-- There are at most two sides left. Apply the same parity count as
for the even rim, now charging a complete side for every odd circuit. -/
theorem right_singleton (tight : W.TightRight) (mix : ¬W.Separated)
    (size : W.sides true = 3) (odd : W.rightOdd % 2 = 1) (no : ¬W.SameOrder true) :
    ∃ b ∈ W.rightOnly, (W.part b).sides true = 1 ∧
      ∀ j, j ≠ b → j ∈ W.leftBlocks := by
  have count := W.right_limit h mix size
  have exposed {i} (m : W.block i ∈ W.rightOnly) : W.kind i = true ∧ W.Exposed i := by
    obtain ⟨k,a,_⟩ := W.right_end o split tight m
    refine ⟨k,?_⟩
    by_cases t : W.join (i,false) = (i,false)
    · exact ⟨_,t⟩
    exact ⟨_,a.mpr t⟩
  have same (j) (t : j ∈ W.rightOnly) :
      (W.part j).sides true % 2 = (W.part j).oddCycles % 2 := by
    let V := W.part j
    have r := W.ordered_part j o
    have n := W.in_right.mp t
    by_cases h : V.Loop
    · rw [V.closed_odd_count r (split.restrict _) n (tight _ t) (W.connected_part j) h]
      exact (Nat.mod_mod _ _).symm
    have z : V.oddCycles = 0 := V.odd_cycles_zero.mpr fun c m => (h ⟨c,m⟩).elim
    have one : V.sides true ≠ 1 := by
      intro one
      apply h
      apply V.single_closed r (split.restrict j) n (tight j t) one
      intro i
      have l := exposed (i := i.val) (i.property.symm ▸ t)
      have u := exposed (i := W.swap i.val) (by rw [W.block_swap,i.property]; exact t)
      exact W.reversed no l.1 u.1 l.2 u.2
    have small : V.sides true ≤ 2 :=
      (single_le_sum (f := fun j => (W.part j).sides true) (fun _ _ => Nat.zero_le _) t).trans count
    change V.sides true % 2 = V.oddCycles % 2
    omega
  obtain ⟨b,m,one,nil⟩ := single_odd _ _ count odd same
  refine ⟨b,m,one,fun j ne => W.in_left.mpr ?_⟩
  by_contra v
  have t := W.in_right.mpr v
  exact ((h j).rim true |>.mp (W.right_meets h tight t)).ne' (nil _ t ne)

end Wiring

end
end PolygonDissection.Research.RowGraph
