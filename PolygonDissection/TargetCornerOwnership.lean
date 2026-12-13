import PolygonDissection.ProblemStatement
import Mathlib.Tactic.FinCases

/-! Corner ownership for the normalized problem. No boundary-angle
formalization or simple-polygon premise is needed for this metric step.
Draft pending Lean build and audit. -/
open Set
namespace PolygonDissection.TargetCornerOwnership
open ProblemStatement
noncomputable section

def corner (a : ℝ) (i : Fin 3) : Plane :=
  if i.val = 0 then (0,0) else if i.val = 1 then (a,0)
  else (a/2,Real.sqrt 3*a/2)

theorem corner_mem (a : ℝ) (i : Fin 3) : corner a i ∈ triangle a := by
  apply subset_convexHull ℝ
  fin_cases i <;> simp [corner]

theorem corner_dist (a : ℝ) (i j : Fin 3) (hne : i ≠ j) :
    sqDist (corner a i) (corner a j) = a^2 := by
  have hsq : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hh : (Real.sqrt 3*a)^2 = 3*a^2 := by
    rw [mul_pow,hsq]
  fin_cases i <;> fin_cases j <;> norm_num [corner,sqDist] at hne ⊢ <;> nlinarith [hh]

theorem square_diameter (p q : Plane) (hp : p ∈ square 1) (hq : q ∈ square 1) :
    sqDist p q ≤ 2 := by
  change 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 at hp
  change 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 at hq
  have hx : (p.1-q.1)^2 ≤ 1 := by
    have ha : 0 ≤ 1-(p.1-q.1) := by linarith [hp.2.1,hq.1]
    have hb : 0 ≤ 1+(p.1-q.1) := by linarith [hp.1,hq.2.1]
    nlinarith [mul_nonneg ha hb]
  have hy : (p.2-q.2)^2 ≤ 1 := by
    have ha : 0 ≤ 1-(p.2-q.2) := by linarith [hp.2.2.2,hq.2.2.1]
    have hb : 0 ≤ 1+(p.2-q.2) := by linarith [hp.2.2.1,hq.2.2.2]
    nlinarith [mul_nonneg ha hb]
  dsimp [sqDist]
  linarith

theorem normalized_side_sq_gt_two : 2 < unitAreaSide^2 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3sq : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3lt : Real.sqrt 3 < 2 := by nlinarith
  have hr : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.2 h3
  have hrsq : (Real.sqrt (Real.sqrt 3))^2 = Real.sqrt 3 :=
    Real.sq_sqrt h3.le
  have hprod : unitAreaSide^2 * Real.sqrt 3 = 4 := by
    rw [← hrsq,← mul_pow]
    have h : unitAreaSide * Real.sqrt (Real.sqrt 3) = 2 := by
      unfold unitAreaSide
      exact div_mul_cancel₀ _ (ne_of_gt hr)
    rw [h]
    norm_num
  by_contra hn
  have hle := mul_le_mul_of_nonneg_right (le_of_not_gt hn) h3.le
  rw [hprod] at hle
  linarith

/-- Any piece which fits rigidly into the unit square contains at most
one of the three standard triangle corners. -/
theorem distinct_corners_not_same_piece (a : ℝ) (ha : 2 < a^2)
    (P : Set Plane) (f : RigidMotion) (hfit : f.toEquiv '' P ⊆ square 1)
    (i j : Fin 3) (hne : i ≠ j) (hi : corner a i ∈ P) (hj : corner a j ∈ P) : False := by
  have hd := square_diameter (f.toEquiv (corner a i)) (f.toEquiv (corner a j))
    (hfit ⟨_,hi,rfl⟩) (hfit ⟨_,hj,rfl⟩)
  rw [f.preserves,corner_dist a i j hne] at hd
  linarith

/-- For an at-most-three common dissection, exactly three pieces are
forced and every target corner has exactly one owner. The equivalence
also identifies the unique corner of each piece, with no angle facts. -/
theorem corner_owners {m : ℕ} (hm : m ≤ 3)
    (P : Fin m → Set Plane) (f : Fin m → RigidMotion)
    (hT : (⋃ i, P i) = triangle unitAreaSide)
    (hS : (⋃ i, (f i).toEquiv '' P i) = square 1) :
    m = 3 ∧ ∃ e : Fin 3 ≃ Fin m,
      ∀ i j, corner unitAreaSide i ∈ P j ↔ e i = j := by
  classical
  have hf (j : Fin m) : (f j).toEquiv '' P j ⊆ square 1 := by
    intro x hx
    rw [← hS]
    exact mem_iUnion.mpr ⟨j,hx⟩
  have hex (i : Fin 3) : ∃ j, corner unitAreaSide i ∈ P j := by
    have h := corner_mem unitAreaSide i
    rw [← hT] at h
    exact mem_iUnion.mp h
  choose g hg using hex
  have hdistinct (i j : Fin 3) (k : Fin m)
      (hi : corner unitAreaSide i ∈ P k) (hj : corner unitAreaSide j ∈ P k) :
      i = j := by
    by_contra hn
    exact distinct_corners_not_same_piece _ normalized_side_sq_gt_two _ _ (hf k) i j hn hi hj
  have hinj : Function.Injective g := by
    intro i j hij
    exact hdistinct i j (g j) (hij ▸ hg i) (hg j)
  have hc := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hc
  have heq : m = 3 := by omega
  subst m
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
  refine ⟨rfl,e,fun i j => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨k,hk⟩ := e.surjective j
    have hk' : g k = j := hk
    have hi := hdistinct i k j h (hk' ▸ hg k)
    rw [hi,hk]
  · intro h
    change g i = j at h
    exact h ▸ hg i

theorem common_dissection_corner_owners {kind : Set Plane → Prop} {m : ℕ}
    (hm : m ≤ 3) (h : CommonDissection kind (triangle unitAreaSide) (square 1) m) :
    m = 3 ∧ ∃ P : Fin m → Set Plane, ∃ f : Fin m → RigidMotion,
      (∀ i, kind (P i)) ∧ (⋃ i, P i) = triangle unitAreaSide ∧
      (⋃ i, (f i).toEquiv '' P i) = square 1 ∧
      Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
      Pairwise (fun i j => Disjoint (interior ((f i).toEquiv '' P i))
        (interior ((f j).toEquiv '' P j))) ∧
      ∃ e : Fin 3 ≃ Fin m, ∀ i j, corner unitAreaSide i ∈ P j ↔ e i = j := by
  obtain ⟨P,f,hkind,hT,hS,hdisT,hdisS⟩ := h
  obtain ⟨hthree,e,he⟩ := corner_owners hm P f hT hS
  exact ⟨hthree,P,f,hkind,hT,hS,hdisT,hdisS,e,he⟩

end
end PolygonDissection.TargetCornerOwnership
