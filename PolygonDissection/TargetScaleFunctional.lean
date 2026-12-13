import PolygonDissection.ScalarDescent

/-! Separate the two target scales without importing the cyclotomic
matrix construction. The original scale API remains in the same namespace. -/
namespace PolygonDissection.RationalAngleScales

def scales (a : ℝ) : Fin 2 → ℝ := ![1,a]

theorem independent_scales (K : Subfield ℝ) (a : ℝ) (ha : a ∉ K) :
    LinearIndependent K (scales a) := by
  apply (LinearIndependent.pair_iff' (one_ne_zero : (1 : ℝ) ≠ 0)).mpr
  intro k hk
  have he : (k : ℝ) = a := by simpa [Subfield.smul_def] using hk
  exact ha (he ▸ k.property)

theorem target_functional (K : Subfield ℝ) (a : ℝ) (ha : a ∉ K) :
    ∃ ℓ : ℝ →ₗ[K] K, ℓ 1 = 0 ∧ ℓ a = 1 := by
  obtain ⟨ℓ,h⟩ := ScalarDescent.exists_coordinate_functional _ (independent_scales K a ha) 1
  exact ⟨ℓ,by simpa [scales] using h 0,by simpa [scales] using h 1⟩

end PolygonDissection.RationalAngleScales
