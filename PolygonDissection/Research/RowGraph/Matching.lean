import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Irrational
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod

/-! # Enumerating pairs and orienting two perfect matchings

Two involutions without fixed points always admit a simultaneous
two-colouring, even on an infinite set. Their product has two
opposite orbits on each alternating component.
The last two tests concern the paired signs and two length scales.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators
noncomputable section

abbrev Bit := ZMod 2
abbrev Occ (E : Type*) := E × Bool

def mate (i : Occ E) : Occ E := (i.1,!i.2)

@[simp] theorem mate_twice (i : Occ E) : mate (mate i) = i := by simp [mate]
theorem mate_ne (i : Occ E) : mate i ≠ i := by rcases i with ⟨e,b⟩; cases b <;> simp [mate]

variable {X : Type*}

/-- An alternating walk of even length cannot join the ends of
one of the two matched edges. Strip the first and last moves. -/
theorem no_even_return (a b : X → X) (ha : Function.Involutive a) (hb : Function.Involutive b)
    (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) (x : X) (n : ℕ) :
    (b ∘ a)^[n] x ≠ a x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact (fa x).symm
  | one => exact fb _
  | more n ih _ =>
    intro eq
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply'] at eq
    change b (a _) = a x at eq
    have hi := congrArg a (congrArg b eq)
    rw [hb,ha] at hi
    exact ih _ hi

/-- A double cover trivializes as soon as one point in each pair
has been distinguished. The given choice fixes the Boolean labels. -/
theorem matching_equiv (p : X → X) (inv : Function.Involutive p) (P : X → Prop)
    (rev : ∀ x, P (p x) ↔ ¬P x) :
    ∃ g : Occ {x // P x} ≃ X, ∀ x,
      g (x,false) = x.val ∧ g (x,true) = p x.val := by
  let e : {x // P x} ≃ {x // ¬P x} :=
    (inv.toPerm p).subtypeEquiv (fun x => by
      change P x ↔ ¬P (p x)
      rw [rev,not_not])
  exact ⟨(Equiv.prodComm _ _).trans ((Equiv.boolProdEquivSum _).trans
    ((Equiv.sumCongr (Equiv.refl _) e).trans (Equiv.sumCompl P))), fun _ => ⟨rfl,rfl⟩⟩

/-- Either matching interchanges the two orbits of the product.
Stating the result for arbitrary types accommodates infinite paths. -/
theorem alternating_coloring (a b : X → X)
    (ha : Function.Involutive a) (hb : Function.Involutive b)
    (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) :
    ∃ d : X → Bool, (∀ x, d (a x) = !d x) ∧ (∀ x, d (b x) = !d x) := by
  let τ : Perm X := (ha.toPerm a).trans (hb.toPerm b)
  let π : X → Quotient (SameCycle.setoid τ) := Quotient.mk _
  letI : LinearOrder (Quotient (SameCycle.setoid τ)) := WellOrderingRel.isWellOrder.linearOrder
  have ne (x) : π x ≠ π (a x) := by
    intro eq
    obtain ⟨n,en⟩ : τ.SameCycle x (a x) := Quotient.exact eq
    rcases n with n|n
    · rw [Int.ofNat_eq_coe,zpow_natCast,Perm.coe_pow] at en
      exact no_even_return a b ha hb fa fb x n en
    rw [zpow_negSucc,inv_eq_iff_eq] at en
    rw [Perm.coe_pow] at en
    exact no_even_return a b ha hb fa fb (a x) (n+1) (en.symm.trans (ha x).symm)
  have step (x) : π (b (a x)) = π x :=
    Quotient.sound (show τ.SameCycle (τ x) x from sameCycle_apply_left.mpr .rfl)
  let c := fun x => decide (π x < π (a x))
  have flip (x) : c (a x) = !c x := by
    rcases lt_or_gt_of_ne (ne x) with lt|gt
    · simp [c,ha x,lt,not_lt.mpr lt.le]
    simp [c,ha x,gt,not_lt.mpr gt.le]
  refine ⟨c,flip,fun x => ?_⟩
  have same (y) : c (b (a y)) = c y := by
    have t := step (a (b (a y)))
    rw [ha,hb] at t
    simp only [c,step,t.symm]
  simpa only [ha x] using (same (a x)).trans (flip x)

universe u
/-- Select one representative per two-cycle. The enumeration intertwines
the actual partner with the Boolean flip, leaving distinct pairs distinct. -/
theorem enumerate {X : Type u} [Finite X] (p : X → X)
    (inv : Function.Involutive p) (free : ∀ x, p x ≠ x) :
    ∃ E : Type u, Finite E ∧ ∃ g : Occ E ≃ X, ∀ i, g (mate i) = p (g i) := by
  obtain ⟨d,h,_⟩ := alternating_coloring p p inv inv free free
  obtain ⟨g,e⟩ := matching_equiv p inv (fun x => d x = true) (by simp [h])
  refine ⟨_,inferInstance,g,?_⟩
  rintro ⟨x,_|_⟩ <;> simp [mate,(e x).1,(e x).2,inv _]

/-- Multiply one contribution per matched pair. A side colouring is
enough, so that we need no choice of an order around the cycle. -/
theorem paired_product [Fintype X] {F : Type*} [CommMonoid F] (m : X → X) (inv : Function.Involutive m)
    (col : X → Bool) (rev : ∀ x, col (m x) = !col x) (z : X → F) :
    (∏ x, z x) = ∏ x, if col x then z x * z (m x) else 1 := by
  let π := inv.toPerm m
  let v := fun x => if col x then 1 else z x
  have e : (∏ x, v x) = ∏ x, v (m x) := (Equiv.prod_comp π v).symm
  calc
    _ = (∏ x, if col x then z x else 1) * ∏ x, v x := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl (fun x _ => by cases h : col x <;> simp [h,v])
    _ = _ := by
      rw [e,← prod_mul_distrib]
      exact prod_congr rfl (fun x _ => by cases h : col x <;> simp [v,rev,h])

def sign (a : Bit) : ℤ := if a = 0 then 1 else -1

theorem cancel_sign (x y a b : Bit) (h : 1 + a + b = x + y) :
    sign x * sign a + sign y * sign b = 0 := by
  revert x y a b; decide

theorem separate {α : ℝ} (irr : Irrational α) {x y : ℤ}
    (h : (x : ℝ) + (y : ℝ) * α = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra ne
    exact ((irr.intCast_mul ne).intCast_add x).ne_zero h
  exact ⟨by simpa [hy] using h,hy⟩

end
end PolygonDissection.Research.RowGraph
