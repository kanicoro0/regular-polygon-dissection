import Mathlib

/-!
# Scalar descent for finite linear systems

Draft against mathlib v4.19.0. Standalone until an actual Lean build succeeds.
The geometric reduction needs only the two witness forms below, not a
particular Gaussian elimination procedure or an explicit basis of a kernel.
-/

noncomputable section

open scoped BigOperators

namespace PolygonDissection.ScalarDescent

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- A coordinate functional on an independent family extends to the ambient
space. No finiteness assumption on the ambient space or the family is needed. -/
theorem exists_coordinate_functional {T : Type*} [DecidableEq T] (w : T → M)
    (hw : LinearIndependent K w) (t : T) :
    ∃ p : M →ₗ[K] K, ∀ j, p (w j) = if j = t then 1 else 0 := by
  classical
  let f : (T →₀ K) →ₗ[K] M := Finsupp.linearCombination K w
  have hf : LinearMap.ker f = ⊥ := linearIndependent_iff_ker.mp hw
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  let p : M →ₗ[K] K := (Finsupp.lapply t).comp g
  refine ⟨p, ?_⟩
  intro j
  have hj : g (w j) = Finsupp.single j (1 : K) := by
    have h := LinearMap.congr_fun hg (Finsupp.single j (1 : K))
    simpa [f] using h
  change (g (w j)) t = _
  rw [hj, Finsupp.single_apply]

/-- One independent right-hand-side component can be specialized to 1,
with all other independent components specialized to 0. -/
theorem specialize_rhs {I J T : Type*} [Fintype I] [Fintype T]
    (A : J → I → K) (C : J → T → K) (w : T → M)
    (hw : LinearIndependent K w) (x : I → M)
    (hx : ∀ j, (∑ i, A j i • x i) = ∑ t, C j t • w t)
    (t : T) :
    ∃ y : I → K, ∀ j, (∑ i, A j i * y i) = C j t := by
  classical
  obtain ⟨p, hp⟩ := exists_coordinate_functional w hw t
  refine ⟨fun i => p (x i), ?_⟩
  intro j
  have h := congrArg (fun z => p z) (hx j)
  simpa [map_sum, map_smul, smul_eq_mul, hp, mul_ite] using h

/-- A nonzero scalar-linear combination in an ambient vector space has a
nonzero scalar coordinate. This descends a kernel witness to the base field. -/
theorem kernel_witness {I J : Type*} [Fintype I]
    (A : J → I → K) (b : I → K) (x : I → M)
    (hx : ∀ j, (∑ i, A j i • x i) = 0)
    (hn : (∑ i, b i • x i) ≠ 0) :
    ∃ y : I → K, (∀ j, (∑ i, A j i * y i) = 0) ∧
      (∑ i, b i * y i) ≠ 0 := by
  classical
  let B := Basis.ofVectorSpace K M
  have hc : ∃ t, B.coord t (∑ i, b i • x i) ≠ 0 := by
    by_contra! h
    exact hn (B.forall_coord_eq_zero_iff.mp h)
  obtain ⟨t, ht⟩ := hc
  refine ⟨fun i => B.coord t (x i), ?_, ?_⟩
  · intro j
    have h := congrArg (fun z => B.coord t z) (hx j)
    simpa [map_sum, map_smul, smul_eq_mul] using h
  · simpa [map_sum, map_smul, smul_eq_mul] using ht

/-- Matrix-kernel non-inclusion: one failed row is enough to descend. -/
theorem kernel_noninclusion {I J L : Type*} [Fintype I]
    (A : J → I → K) (N : L → I → K) (x : I → M)
    (hx : ∀ j, (∑ i, A j i • x i) = 0)
    (hn : ∃ l, (∑ i, N l i • x i) ≠ 0) :
    ∃ y : I → K, (∀ j, (∑ i, A j i * y i) = 0) ∧
      ∃ l, (∑ i, N l i * y i) ≠ 0 := by
  obtain ⟨l, hl⟩ := hn
  obtain ⟨y, hy, hyl⟩ := kernel_witness A (N l) x hx hl
  exact ⟨y, hy, l, hyl⟩

end PolygonDissection.ScalarDescent
