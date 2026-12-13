import PolygonDissection.ProblemNormalization

/-! The affine formula shared by rigid area and finite orbit barycentres. -/
namespace PolygonDissection.ProblemArea
open ProblemStatement ProblemNormalization
noncomputable section

def linearColumns (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun p := (p.1*u.1+p.2*v.1,p.1*u.2+p.2*v.2)
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring
  map_smul' t p := by apply Prod.ext <;> dsimp <;> ring

/-- Affinity of every rigid motion follows from the already checked
distance-square interpolation theorem. -/
theorem rigid_affine (f : RigidMotion) (p : Plane) :
    f.toEquiv p = f.toEquiv (0,0) +
      linearColumns (f.toEquiv (1,0)-f.toEquiv (0,0))
        (f.toEquiv (0,1)-f.toEquiv (0,0)) p := by
  have hp : mix (mix (0,0) (1,0) (2*p.1))
      (mix (0,0) (0,1) (2*p.2)) (1/2) = p := by
    apply Prod.ext <;> dsimp [mix] <;> ring
  have h := congrArg f.toEquiv hp
  rw [rigid_preserves_mix, rigid_preserves_mix, rigid_preserves_mix] at h
  rw [← h]
  apply Prod.ext <;> dsimp [mix,linearColumns] <;> ring

end
end PolygonDissection.ProblemArea
