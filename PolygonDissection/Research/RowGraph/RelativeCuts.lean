import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Relative cuts of two graphs on the same edge set

Potentials on one graph vanish at *all* prescribed vertices. The
other graph need only provide a specified family of tests. This
works over arbitrary fields and allows loops and parallel edges. -/
namespace PolygonDissection.Research.RowGraph
open Finset LinearMap
open Function (Injective)
open scoped Classical
noncomputable section

variable {K X Y E : Type*} [Field K] [Fintype E]

/-- The two support sizes add to at most the number of edges. At
equality the tests detect exactly the prescribed potentials. -/
theorem orthogonal_range (A : Finset X) (B : Finset Y)
    (f : (A → K) →ₗ[K] (E → K)) (g : (B → K) →ₗ[K] (E → K))
    (hf : Injective f) (hg : Injective g)
    (orth : ∀ p q, ∑ e, f p e * g q e = 0) :
    A.card + B.card ≤ Fintype.card E ∧
    (A.card + B.card = Fintype.card E → ∀ w : E → K,
      (∀ q, ∑ e, w e * g q e = 0) → ∃ p, f p = w) := by
  let D := (1 : Matrix E E K).toBilin'
  have dot (x y : E → K) : D y x = ∑ e, x e * y e := by
    unfold D
    rw [Matrix.toBilin'_apply',Matrix.one_mulVec,dotProduct_comm]
    rfl
  have nd : D.Nondegenerate := Matrix.nondegenerate_toBilin'_iff.mpr
    (Matrix.nondegenerate_of_det_ne_zero (by simp))
  have refl : D.IsRefl := by
    intro x y h
    rw [dot] at h ⊢
    simpa only [mul_comm] using h
  have mem (w : E → K) (t : ∀ q, ∑ e, w e * g q e = 0) :
      w ∈ D.orthogonal (LinearMap.range g) := by
    rintro _ ⟨q,rfl⟩
    exact (dot w _).trans (t q)
  have sub : LinearMap.range f ≤ D.orthogonal (LinearMap.range g) := by
    rintro _ ⟨p,rfl⟩
    exact mem _ (orth p)
  have rank := D.finrank_add_finrank_orthogonal refl (LinearMap.range g)
  rw [D.orthogonal_top_eq_bot nd refl,inf_bot_eq,finrank_bot,add_zero,
    finrank_range_of_inj hg,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at rank
  have le := Submodule.finrank_mono sub
  rw [finrank_range_of_inj hf,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at le
  refine ⟨by omega,fun eq w t => ?_⟩
  have same := Submodule.eq_of_le_of_finrank_le sub (by
    rw [finrank_range_of_inj hf,Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
    omega)
  exact show w ∈ LinearMap.range f from same.symm ▸ mem w t

namespace RelativeCut

def pad (A : Finset X) (p : A → K) (x : X) : K :=
  if h : x ∈ A then p ⟨x,h⟩ else 0

theorem off (A : Finset X) (p : A → K) : ∀ x ∉ A, pad A p x = 0 :=
  fun _ h => dif_neg h

def diff (A : Finset X) (s t : E → X) : (A → K) →ₗ[K] (E → K) where
  toFun p e := pad A p (s e) - pad A p (t e)
  map_add' x y := by
    funext i
    simp only [pad,Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    funext i
    simp only [pad,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

omit [Fintype E] in
theorem injective (A : Finset X) (s t : E → X)
    (pin : ∃ x, x ∉ A)
    (conn : ∀ p : X → K, (∀ e, p (s e) = p (t e)) → ∀ i j, p i = p j) :
    Injective (diff (K := K) A s t) := by
  obtain ⟨x,hx⟩ := pin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have h := conn (pad A p) fun e => sub_eq_zero.mp (congrFun hp e)
  ext i
  simpa [pad,i.property,hx] using h i.val x

/-- No planarity, orientability or embedding is required. The connectedness
hypotheses are just the universal property of edge-constant functions. -/
theorem duality (A : Finset X) (B : Finset Y) (s t : E → X) (u v : E → Y)
    (a : ∃ x, x ∉ A) (b : ∃ y, y ∉ B)
    (c : ∀ p : X → K, (∀ e, p (s e) = p (t e)) → ∀ i j, p i = p j)
    (d : ∀ q : Y → K, (∀ e, q (u e) = q (v e)) → ∀ i j, q i = q j)
    (orth : ∀ (p : X → K) (q : Y → K), (∀ i ∉ A, p i = 0) → (∀ j ∉ B, q j = 0) →
      ∑ e, (p (s e) - p (t e)) * (q (u e) - q (v e)) = 0) :
    A.card + B.card ≤ Fintype.card E ∧
    (A.card + B.card = Fintype.card E → ∀ w : E → K,
      (∀ q : Y → K, (∀ j ∉ B, q j = 0) →
        ∑ e, w e * (q (u e) - q (v e)) = 0) →
      ∃ p : X → K, (∀ i ∉ A, p i = 0) ∧ ∀ e, p (s e) - p (t e) = w e) := by
  obtain ⟨le,sat⟩ := orthogonal_range A B _ _ (injective A s t a c) (injective B u v b d)
    fun p q => orth _ _ (off A p) (off B q)
  refine ⟨le,?_⟩
  intro eq w test
  obtain ⟨p,h⟩ := sat eq w fun q => test _ (off B q)
  exact ⟨_,off A p,fun e => congrFun h e⟩

end RelativeCut

end
end PolygonDissection.Research.RowGraph
