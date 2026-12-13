import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Order on both banks of a straight row

The coordinate can be chosen separately on every cycle. Intervals
with the same orientation must have disjoint relative interiors.
This is used to separate a turn from the other side of its level.
Half-open intervals also give a unique owner at a subdivision point.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {σ : Perm ι} {p : ι → ℝ} {x y : ι}

/-- A finite dynamics with at most one non-increasing step has a
single eventual cycle. In particular any invariant is constant.
Neither the step nor the key needs to be injective. -/
theorem constant_of_one_descent {X Y : Type*} [Finite X] [LinearOrder Y]
    (σ : X → X) (k : X → Y)
    (desc : ∀ a b, k (σ a) ≤ k a → k (σ b) ≤ k b → a = b)
    {Z : Sort*} (f : X → Z) (stable : ∀ x, f (σ x) = f x) (x y : X) : f x = f y := by
  classical
  letI := Fintype.ofFinite X
  have peak (a) : ∃ b, f b = f a ∧ k (σ b) ≤ k b := by
    obtain ⟨b,h,m⟩ := Finset.exists_max_image (Finset.univ.filter (fun j => f j = f a)) k
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have e := (Finset.mem_filter.mp h).2
    exact ⟨b,e,m (σ b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(stable b).trans e⟩)⟩
  obtain ⟨a,t,u⟩ := peak x
  obtain ⟨b,q,w⟩ := peak y
  exact t.symm.trans ((congrArg f (desc a b u w)).trans q)

theorem along_cycle [Finite ι] (xy : σ.SameCycle x y) {P : ι → Prop}
    (start : P x) (step : ∀ i, σ.SameCycle x i → P i → P (σ i)) : P y := by
  obtain ⟨n,rfl⟩ := xy.exists_nat_pow_eq
  clear xy
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact step _ (sameCycle_pow_right.mpr .rfl) ih

theorem cycle_constant [Finite ι] {Z : Sort*} (f : ι → Z) (stable : ∀ i, f (σ i) = f i)
    (xy : σ.SameCycle x y) : f x = f y :=
  along_cycle xy (P := fun a => f x = f a) rfl (fun i _ h => h.trans (stable i).symm)

/-- There is a first passage across any cut separating two points
of a finite cyclic walk. -/
theorem cycle_exit [Finite ι] (xy : σ.SameCycle x y) (P : ι → Prop) (hx : P x) (hy : ¬P y) :
    ∃ z, σ.SameCycle x z ∧ P z ∧ ¬P (σ z) := by
  by_contra! none
  exact hy (along_cycle xy hx none)

def Up (σ : Perm ι) (p : ι → ℝ) (i : ι) := p i < p (σ i)
def Peak (σ : Perm ι) (p : ι → ℝ) (i : ι) := Up σ p i ∧ p (σ (σ i)) < p (σ i)

/-- Local order on each of the two sides of a row. -/
structure Banks (σ : Perm ι) (p : ι → ℝ) : Prop where
  nonzero : ∀ i, p i ≠ p (σ i)
  up : ∀ i j, σ.SameCycle i j → Up σ p i → Up σ p j →
    p i < p (σ j) → p j < p (σ i) → i = j
  down : ∀ i j, σ.SameCycle i j → p (σ i) < p i → p (σ j) < p j →
    p (σ i) < p j → p (σ j) < p i → i = j

namespace Banks
variable (h : Banks σ p)
include h

theorem neg : Banks σ (-p) := by
  constructor
  · simpa using h.nonzero
  · simp only [Up,Pi.neg_apply,neg_lt_neg_iff]
    exact fun i j e a b c d => h.down i j e a b d c
  · simp only [Pi.neg_apply,neg_lt_neg_iff]
    exact fun i j e a b c d => h.up i j e a b d c

variable [Finite ι]

/-- After a peak the walk stays in the closed lower half-line.
An incoming step reaching the peak from below is the peak step itself. -/
theorem peak_bound (top : Peak σ p x) (xy : σ.SameCycle x y) :
    p y < p (σ x) ∧ p (σ y) ≤ p (σ x) ∨ y = σ x := by
  let P := fun z => p z < p (σ x) ∧ p (σ z) ≤ p (σ x) ∨ z = σ x
  have bound (i) (same : σ.SameCycle x i) (low : p i < p (σ x)) : P i := by
    left
    refine ⟨low,le_of_not_gt ?_⟩
    intro hi
    have eq := h.up x i same top.1 (low.trans hi) (top.1.trans hi) low
    exact hi.ne (congrArg (fun j => p (σ j)) eq)
  apply along_cycle xy (P := P) (Or.inl ⟨top.1,le_rfl⟩)
  rintro i same (⟨low,le⟩|rfl)
  · rcases le.lt_or_eq with lt|eq
    · exact bound _ (sameCycle_apply_right.mpr same) lt
    exact Or.inr (congrArg σ (h.up x i same top.1 (low.trans_eq eq.symm)
      (top.1.trans_eq eq.symm) low).symm)
  · exact bound _ (sameCycle_apply_right.mpr same) top.2

theorem peak_unique (xy : σ.SameCycle x y) (tx : Peak σ p x) (ty : Peak σ p y) : x = y := by
  have bound (a b : ι) (ab : σ.SameCycle a b) (ha : Peak σ p a) :
      p (σ b) ≤ p (σ a) := by
    rcases h.peak_bound ha ab with ⟨_,le⟩|rfl
    · exact le
    · exact ha.2.le
  exact h.up _ _ xy tx.1 ty.1 (tx.1.trans_le (bound y x xy.symm ty))
    (ty.1.trans_le (bound x y xy tx))

theorem peak_exists (a : ι) : ∃ i, σ.SameCycle a i ∧ Peak σ p i := by
  letI := Fintype.ofFinite ι
  let S := univ.filter (σ.SameCycle a)
  obtain ⟨j,hj,hi⟩ := S.exists_max_image p ⟨a,mem_filter.mpr ⟨mem_univ _,.rfl⟩⟩
  have sj := (mem_filter.mp hj).2
  have prev : σ.SameCycle a (σ.symm j) := sameCycle_inv_apply_right.mpr sj
  have left := lt_of_le_of_ne (hi _ (mem_filter.mpr ⟨mem_univ _,prev⟩))
    (show p (σ.symm j) ≠ p j by simpa only [apply_symm_apply] using h.nonzero (σ.symm j))
  have right := lt_of_le_of_ne (hi _ (mem_filter.mpr
    ⟨mem_univ _,sameCycle_apply_right.mpr sj⟩)) (h.nonzero j).symm
  exact ⟨_,prev,by simpa only [Peak,Up,apply_symm_apply] using And.intro left right⟩

theorem step_at_peak (t : Peak σ p x) (xy : σ.SameCycle x y) :
    p y ≤ p (σ x) ∧ (p y = p (σ x) ↔ y = σ x) := by
  rcases h.peak_bound t xy with ⟨lt,_⟩|rfl
  · exact ⟨lt.le,fun e => (lt.ne e).elim,fun e => congrArg p e⟩
  · exact ⟨le_rfl,by simp⟩

/-- The exact two turn positions. The step before each is uniquely
determined, so a turn is identified by an occurrence, not just by a point. -/
theorem turns (a : ι) :
    ∃ j k, σ.SameCycle a j ∧ σ.SameCycle a k ∧ j ≠ k ∧ Peak σ p j ∧ Peak σ (-p) k ∧
      ∀ i, σ.SameCycle a i → ((Up σ p i ≠ Up σ p (σ i)) ↔ i = j ∨ i = k) := by
  obtain ⟨j,hj,tj⟩ := h.peak_exists a
  obtain ⟨k,hk,tk⟩ := h.neg.peak_exists a
  have down : ∀ i, Peak σ (-p) i ↔ p (σ i) < p i ∧ Up σ p (σ i) := by simp [Peak,Up]
  refine ⟨j,k,hj,hk,fun e => (not_le.mpr tj.1) (e.symm ▸ ((down k).mp tk).1.le),tj,tk,?_⟩
  intro i hi
  constructor
  · intro flip
    rcases lt_or_gt_of_ne (h.nonzero i) with up|dn
    · have ne : ¬Up σ p (σ i) := fun hu => flip (propext ⟨fun _ => hu,fun _ => up⟩)
      exact .inl (h.peak_unique (hi.symm.trans hj)
        ⟨up,lt_of_le_of_ne (le_of_not_gt ne) (h.nonzero _).symm⟩ tj)
    · have up : Up σ p (σ i) := by
        apply Classical.byContradiction
        intro bad
        exact flip (propext ⟨fun e => (not_le.mpr dn e.le).elim,fun e => (bad e).elim⟩)
      exact .inr (h.neg.peak_unique (hi.symm.trans hk) ((down i).mpr ⟨dn,up⟩) tk)
  · rintro (rfl|rfl) e
    · exact not_le.mpr tj.2 ((iff_of_eq e).mp tj.1).le
    · exact not_le.mpr ((down _).mp tk).1 ((iff_of_eq e).mpr ((down _).mp tk).2).le

/-- Each bank partitions the common interval. Left endpoints are
included and right endpoints excluded on both banks. -/
theorem partition (xy : σ.SameCycle x y) {t : ℝ} (hx : p x ≤ t) (hy : t < p y) :
    (∃! i, σ.SameCycle x i ∧ p i ≤ t ∧ t < p (σ i)) ∧
    (∃! j, σ.SameCycle x j ∧ p (σ j) ≤ t ∧ t < p j) := by
  obtain ⟨i,hi,a,b⟩ := cycle_exit xy (fun u => p u ≤ t) hx (not_le.mpr hy)
  obtain ⟨j,hj,c,d⟩ := cycle_exit xy.symm (fun u => t < p u) hy (not_lt.mpr hx)
  replace b := lt_of_not_ge b
  replace d := le_of_not_gt d
  have j' := xy.trans hj
  refine ⟨⟨i,⟨hi,a,b⟩,?_⟩,⟨j,⟨j',d,c⟩,?_⟩⟩
  · rintro k ⟨hk,e,f⟩
    exact h.up _ _ (hk.symm.trans hi) (e.trans_lt f) (a.trans_lt b) (e.trans_lt b) (a.trans_lt f)
  · rintro k ⟨hk,e,f⟩
    exact h.down _ _ (hk.symm.trans j') (e.trans_lt f) (d.trans_lt c) (e.trans_lt c) (d.trans_lt f)

end Banks
end
end PolygonDissection.Research.RowGraph
