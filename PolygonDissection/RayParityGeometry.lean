import PolygonDissection.RayParityAlgebra
import PolygonDissection.LocalRotationCover
import Mathlib.Tactic.FunProp

/-! Local constancy in continuous sheared coordinates.
An edge is numbered from its smaller horizontal coordinate to its larger
one. The ordinate of its supporting line is evaluated at the query's
horizontal coordinate; no physical change of polygon coordinates is made. -/

open Set
open scoped BigOperators
namespace PolygonDissection.RayParityGeometry
open RayParityAlgebra
noncomputable section

def bit (P : Prop) : ZMod 2 := by
  classical
  exact if P then 1 else 0

def height (a b c d t : ℝ) : ℝ := c + (d-c)*(t-a)/(b-a)

theorem height_left (a b c d : ℝ) : height a b c d a = c := by
  simp [height]

theorem height_right (a b c d : ℝ) (h : a < b) :
    height a b c d b = d := by
  have hn : b-a ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  unfold height
  field_simp [hn]

theorem continuous_height (a b c d : ℝ) : Continuous (height a b c d) := by
  unfold height
  fun_prop

/-- A step can change locally only at its threshold. -/
theorem step_neighborhood {X : Type*} [TopologicalSpace X]
    (x : X → ℝ) (hx : Continuous x) (p : X) (a : ℝ) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, bit (a ≤ x z) ≠ bit (a ≤ x p) → x p = a := by
  by_cases h : x p = a
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ => h⟩
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · refine ⟨{z | x z < a},isOpen_lt hx continuous_const,hlt,?_⟩
      intro z hz hn
      change x z < a at hz
      exact False.elim (hn (by simp [bit,not_le_of_gt hz,not_le_of_gt hlt]))
    · refine ⟨{z | a < x z},isOpen_lt continuous_const hx,hgt,?_⟩
      intro z hz hn
      change a < x z at hz
      exact False.elim (hn (by simp [bit,le_of_lt hz,le_of_lt hgt]))

/-- For one edge choose a locally fixed sign. Outside its closed
projection both endpoint steps agree, so the contribution is zero.
Inside the projection the off-edge condition makes its sign locally
constant. At either threshold the sign is the vertex's ordinate bit. -/
theorem edge_neighborhood {X : Type*} [TopologicalSpace X]
    (x y : X → ℝ) (hx : Continuous x) (hy : Continuous y) (p : X)
    (a b c d : ℝ) (hab : a < b)
    (hoff : a ≤ x p → x p ≤ b → y p ≠ height a b c d (x p)) :
    ∃ U : Set X, ∃ k : ZMod 2, IsOpen U ∧ p ∈ U ∧
      (∀ z ∈ U,
        bit (y z < height a b c d (x z)) *
          (bit (b ≤ x z) - bit (a ≤ x z)) =
        k * (bit (b ≤ x z) - bit (a ≤ x z))) ∧
      (x p = a → k = bit (y p < c)) ∧
      (x p = b → k = bit (y p < d)) := by
  by_cases hleft : x p < a
  · refine ⟨{z | x z < a},0,isOpen_lt hx continuous_const,hleft,?_,?_,?_⟩
    · intro z hz
      change x z < a at hz
      have hz' : x z < b := lt_trans hz hab
      simp [bit,not_le_of_gt hz,not_le_of_gt hz']
    · intro h; linarith
    · intro h; linarith
  by_cases hright : b < x p
  · refine ⟨{z | b < x z},0,isOpen_lt continuous_const hx,hright,?_,?_,?_⟩
    · intro z hz
      change b < x z at hz
      have hz' : a < x z := lt_trans hab hz
      simp [bit,le_of_lt hz,le_of_lt hz']
    · intro h; linarith
    · intro h; linarith
  let H := fun z => height a b c d (x z)
  have hH : Continuous H := (continuous_height a b c d).comp hx
  have hn : y p ≠ H p := hoff (le_of_not_gt hleft) (le_of_not_gt hright)
  let k := bit (y p < H p)
  have hleftBit (h : x p = a) : k = bit (y p < c) := by
    dsimp [k,H]
    rw [h,height_left]
  have hrightBit (h : x p = b) : k = bit (y p < d) := by
    dsimp [k,H]
    rw [h,height_right a b c d hab]
  rcases lt_or_gt_of_ne hn with hl | hr
  · refine ⟨{z | y z < H z},k,isOpen_lt hy hH,hl,?_,hleftBit,hrightBit⟩
    intro z hz
    change y z < H z at hz
    change bit (y z < H z) * _ = k * _
    simp [k,bit,hl,hz]
  · refine ⟨{z | H z < y z},k,isOpen_lt hH hy,hr,?_,hleftBit,hrightBit⟩
    intro z hz
    change H z < y z at hz
    change bit (y z < H z) * _ = k * _
    simp [k,bit,not_lt_of_gt hr,not_lt_of_gt hz]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def value {X : Type*} (x y : X → ℝ) (A B : V → ℝ)
    (u v : E → V) (w : E → ZMod 2) (z : X) : ZMod 2 :=
  ∑ e, w e * (bit (y z < height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x z)) *
    (bit (A (v e) ≤ x z) - bit (A (u e) ≤ x z)))

/-- Actual finite-neighborhood assembly, allowing coincident horizontal
coordinates of arbitrarily many vertices. The off-edge test is precisely
the closed-projection interpolation test for a straight segment. -/
theorem value_locally_constant {X : Type*} [TopologicalSpace X]
    (x y : X → ℝ) (hx : Continuous x) (hy : Continuous y)
    (A B : V → ℝ) (u v : E → V) (w : E → ZMod 2)
    (horder : ∀ e, A (u e) < A (v e))
    (heven : ∀ a, incidence u v w a = 0) (p : X)
    (hoff : ∀ e, A (u e) ≤ x p → x p ≤ A (v e) →
      y p ≠ height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x p)) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, value x y A B u v w z = value x y A B u v w p := by
  classical
  choose U hU hpU hstep using fun a : V => step_neighborhood x hx p (A a)
  choose W k hW hpW hedge hu hv using fun e : E =>
    edge_neighborhood x y hx hy p _ _ _ _ (horder e) (hoff e)
  let N := (⋂ a, U a) ∩ (⋂ e, W e)
  have hN : IsOpen N :=
    (isOpen_iInter_of_finite hU).inter (isOpen_iInter_of_finite hW)
  have hpN : p ∈ N := ⟨mem_iInter.mpr hpU,mem_iInter.mpr hpW⟩
  refine ⟨N,hN,hpN,?_⟩
  intro z hz
  let L (z : X) (a : V) := bit (A a ≤ x z)
  let g (a : V) := bit (y p < B a)
  have hval (z : X) (hz : z ∈ N) :
      value x y A B u v w z = ∑ e, w e * k e * (L z (v e) - L z (u e)) := by
    unfold value
    apply Finset.sum_congr rfl
    intro e _
    rw [hedge e z (mem_iInter.mp hz.2 e), ← mul_assoc]
  rw [hval z hz,hval p hpN]
  apply local_value_eq u v w k (L p) (L z) g heven
  · intro e h
    exact hu e (hstep (u e) z (mem_iInter.mp hz.1 (u e)) h)
  · intro e h
    exact hv e (hstep (v e) z (mem_iInter.mp hz.1 (v e)) h)

/-- A single edge changes the parity under a transverse crossing.
All other edges are off the crossing point; no generic-position condition
on the horizontal coordinates of their endpoints is required. -/
theorem value_cross {X : Type*} [TopologicalSpace X] [DecidableEq E]
    (x y : X → ℝ) (hx : Continuous x) (hy : Continuous y)
    (A B : V → ℝ) (u v : E → V) (w : E → ZMod 2)
    (horder : ∀ e, A (u e) < A (v e)) (p : X) (e : E)
    (ha : A (u e) < x p) (hb : x p < A (v e))
    (hp : y p = height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x p))
    (hoff : ∀ f, f ≠ e → A (u f) ≤ x p → x p ≤ A (v f) →
      y p ≠ height (A (u f)) (A (v f)) (B (u f)) (B (v f)) (x p)) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, x z₁ = x p → x z₂ = x p →
        y z₁ < y p → y p < y z₂ →
        value x y A B u v w z₁ - value x y A B u v w z₂ = w e := by
  classical
  choose W k hW hpW hedge hleft hright using fun f : {f : E // f ≠ e} =>
    edge_neighborhood x y hx hy p
      (A (u f.val)) (A (v f.val)) (B (u f.val)) (B (v f.val))
      (horder f.val) (hoff f.val f.property)
  let U := ⋂ f, W f
  refine ⟨U,isOpen_iInter_of_finite hW,mem_iInter.mpr hpW,?_⟩
  intro z₁ hz₁ z₂ hz₂ hx₁ hx₂ hy₁ hy₂
  let T (z : X) (f : E) : ZMod 2 :=
    w f * (bit (y z < height (A (u f)) (A (v f)) (B (u f)) (B (v f)) (x z)) *
      (bit (A (v f) ≤ x z) - bit (A (u f) ≤ x z)))
  change (∑ f, T z₁ f) - (∑ f, T z₂ f) = w e
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · have hn : (-1 : ZMod 2) = 1 := by decide
    have hy₁' : y z₁ < height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x p) :=
      hy₁.trans_eq hp
    have hy₂' : ¬ y z₂ < height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x p) :=
      not_lt_of_gt (hp.symm.trans_lt hy₂)
    simp [T,hx₁,hx₂,bit,hy₁',hy₂',le_of_lt ha,not_le_of_gt hb,hn]
  · intro f _ hf
    let j : {f : E // f ≠ e} := ⟨f,hf⟩
    have h₁ := hedge j z₁ (mem_iInter.mp hz₁ j)
    have h₂ := hedge j z₂ (mem_iInter.mp hz₂ j)
    change bit (y z₁ < height (A (u f)) (A (v f)) (B (u f)) (B (v f)) (x z₁)) *
      (bit (A (v f) ≤ x z₁) - bit (A (u f) ≤ x z₁)) = _ at h₁
    change bit (y z₂ < height (A (u f)) (A (v f)) (B (u f)) (B (v f)) (x z₂)) *
      (bit (A (v f) ≤ x z₂) - bit (A (u f) ≤ x z₂)) = _ at h₂
    dsimp [T]
    rw [h₁,h₂,hx₁,hx₂,sub_self]
  · simp

end
end PolygonDissection.RayParityGeometry

