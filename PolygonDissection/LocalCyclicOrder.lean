import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Local cyclic order from empty open arcs

Unbuilt standalone draft. An injective real key in an interval shorter
than one period is enough. The successor is a function, not an assumed
permutation or a pre-sorted list. Geometry supplies the two distinct rays
of the local sector and the absence of any intervening ray.
-/
noncomputable section
open scoped BigOperators

namespace PolygonDissection.LocalCyclicOrder

variable {D : Type*} [Fintype D] [Nonempty D]

def gap (P : ℝ) (a : D → ℝ) (i j : D) : ℝ :=
  a j - a i + if a j < a i then P else 0

variable (P : ℝ) (a : D → ℝ) (s : D → D)
variable (ha : Function.Injective a)
variable (hspan : ∀ i j, a i - a j < P)
variable (hfix : ∀ i, s i ≠ i)
variable (hskip : ∀ i j, ¬ (0 < gap P a i j ∧
  gap P a i j < gap P a i (s i)))

include ha hspan in
theorem gap_pos {i j : D} (hne : i ≠ j) :
    0 < gap P a i j := by
  have hne' : a i ≠ a j := fun h => hne (ha h)
  unfold gap
  rcases lt_or_gt_of_ne hne' with h | h <;>
    split_ifs <;> linarith [hspan i j]

include ha hspan hfix hskip in
/-- With no intervening key, the next ray is the immediate cyclic
successor. This proof uses only real inequalities. -/
theorem successor_injective : Function.Injective s := by
  intro i j hij
  by_contra hne
  have hij' : a i ≠ a j := fun h => hne (ha h)
  have hi : a i ≠ a (s j) := by
    intro h
    apply hfix i
    exact hij.trans (ha h).symm
  have hj : a j ≠ a (s j) := fun h => hfix j (ha h).symm
  have hp := gap_pos P a ha hspan hne
  have hq := gap_pos P a ha hspan (Ne.symm hne)
  have h1 : gap P a i (s i) ≤ gap P a i j :=
    le_of_not_gt (fun h => hskip i j ⟨hp,h⟩)
  have h2 : gap P a j (s j) ≤ gap P a j i :=
    le_of_not_gt (fun h => hskip j i ⟨hq,h⟩)
  rw [hij] at h1
  unfold gap at h1 h2
  rcases lt_or_gt_of_ne hij' with hij' | hij' <;>
    rcases lt_or_gt_of_ne hi with hi | hi <;>
    rcases lt_or_gt_of_ne hj with hj | hj <;>
    split_ifs at h1 h2 <;>
    linarith [hspan i j,hspan j i,hspan i (s j),
      hspan j (s j),hspan (s j) i,hspan (s j) j]

include ha hspan hfix hskip in
def successorEquiv : D ≃ D :=
  Equiv.ofBijective s
    (Finite.injective_iff_bijective.mp
      (successor_injective P a s ha hspan hfix hskip))

include hspan hskip in
/-- A wrap can only leave the maximum key. No minimum-key choice is
needed for the angle sum. -/
theorem wrap_max {i : D} (hi : a (s i) < a i) (j : D) :
    a j ≤ a i := by
  by_contra! h
  apply hskip i j
  unfold gap
  rw [if_neg (not_lt_of_ge h.le),if_pos hi]
  constructor <;> linarith [hspan j (s i)]

include ha hspan hfix hskip in
/-- Exactly one gap crosses the cut in the real angle representative. -/
theorem unique_wrap : ∃ M : D, ∀ i, a (s i) < a i ↔ i = M := by
  classical
  obtain ⟨M,_,hM⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hm : ∀ i, a i ≤ a M := fun i => hM i (Finset.mem_univ i)
  have hne : a (s M) ≠ a M := fun h => hfix M (ha h)
  have hwrap : a (s M) < a M := lt_of_le_of_ne (hm _) hne
  refine ⟨M,fun i => ⟨?_,?_⟩⟩
  · intro h
    exact ha (le_antisymm (hm i) (wrap_max P a s hspan hskip h M))
  · rintro rfl
    exact hwrap

include ha hspan hfix hskip in
/-- The sum of the local positive gaps is one full turn. The successor
permutation and unique wrap are derived rather than assumed. -/
theorem sum_gaps : (∑ i, gap P a i (s i)) = P := by
  classical
  let e := successorEquiv P a s ha hspan hfix hskip
  have hs : (∑ i, a (s i)) = ∑ i, a i := e.sum_comp a
  obtain ⟨M,hM⟩ := unique_wrap P a s ha hspan hfix hskip
  have hw : (∑ i : D, if a (s i) < a i then P else 0) = P := by
    simp_rw [hM]
    simp
  unfold gap
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hs,sub_self,zero_add,hw]

include ha hfix in
/-- Every nonempty successor-closed subset contains the same maximal
key. This is the finite single-cycle property in a usable form;
no orbit enumeration or cycle notation is required. -/
theorem closed_contains_wrap (M : D)
    (hM : ∀ i, a (s i) < a i ↔ i = M)
    (U : Finset D) (hU : U.Nonempty)
    (hclosed : ∀ i ∈ U, s i ∈ U) : M ∈ U := by
  classical
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U a hU
  have hle := hmax (s x) (hclosed x hx)
  have hne : a (s x) ≠ a x := fun h => hfix x (ha h)
  have he := (hM x).mp (lt_of_le_of_ne hle hne)
  simpa [he] using hx

end PolygonDissection.LocalCyclicOrder


namespace PolygonDissection.LocalCyclicOrder

section SkipOne
variable {X : Type*}
variable (s : X ≃ X) (keep : X → Prop) [DecidablePred keep]
variable (hfix : ∀ x, s x ≠ x)
variable (hone : ∀ x y, ¬ keep x → ¬ keep y → x = y)

include hfix hone in
/-- A vertex with a true piece corner has at most one omitted sector.
The next retained sector needs at most two rotation steps. Unbuilt draft. -/
def nextKept (x : {x : X // keep x}) : {x : X // keep x} :=
  if h : keep (s x.val) then ⟨s x.val,h⟩
  else ⟨s (s x.val),by
    by_contra hn
    exact hfix (s x.val) (hone _ _ hn h)⟩

include hfix in
theorem inverse_no_fixed : ∀ x, s.symm x ≠ x := by
  intro x h
  apply hfix x
  have hh := congrArg s h
  simpa only [Equiv.apply_symm_apply] using hh.symm

include hfix hone in
/-- The previous retained sector is obtained by the same operation on
the inverse rotation. There is no general first-return construction. -/
def keptCycle : {x : X // keep x} ≃ {x : X // keep x} where
  toFun := nextKept s keep hfix hone
  invFun := nextKept s.symm keep (inverse_no_fixed s hfix) hone
  left_inv := by
    intro x
    apply Subtype.ext
    by_cases h : keep (s x.val) <;> simp [nextKept,h,x.property]
  right_inv := by
    intro x
    apply Subtype.ext
    by_cases h : keep (s.symm x.val) <;> simp [nextKept,h,x.property]

end SkipOne

section Slots
variable {A : Type*} (s : A ≃ A)

/-- Boolean 0 is the outgoing ray of a retained sector, 1 its incoming
ray. This convention is local to a corner, not a leaf's endpoint bit. -/
def localJoin (d : A × Bool) : A × Bool :=
  if d.2 then (s d.1,false) else (s.symm d.1,true)

theorem localJoin_involutive : Function.Involutive (localJoin s) := by
  rintro ⟨a,b⟩
  cases b <;> simp [localJoin]

theorem localJoin_no_fixed (d : A × Bool) : localJoin s d ≠ d := by
  rintro h
  have hh := congrArg Prod.snd h
  rcases d with ⟨a,b⟩
  cases b <;> simp [localJoin] at hh

end Slots
end PolygonDissection.LocalCyclicOrder
