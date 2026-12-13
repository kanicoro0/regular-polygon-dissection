import PolygonDissection.Research.RowGraph.Aligned
import PolygonDissection.Research.EndpointGeometry.Flags
import PolygonDissection.RigidRayAction
import PolygonDissection.RigidAffineColumns

/-! # Rigid transport of the projected edge contribution

The orientation convention is the one used by the true-edge matching.
A reflected edge is read in reverse. The translation is pulled back
to the first placement *before* applying the scalar projection.
-/
namespace PolygonDissection.Research.RowGraph
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

open ProblemStatement ProblemArea

/-- The affine map underlying the original metric isometry. -/
def asAffine (g : RigidMotion) : Plane →ᵃ[ℝ] Plane :=
  (AffineMap.const ℝ Plane (g.toEquiv (0,0))) +
    (linearColumns (g.toEquiv (1,0)-g.toEquiv (0,0))
      (g.toEquiv (0,1)-g.toEquiv (0,0))).toAffineMap

theorem coe_asAffine (g : RigidMotion) : (asAffine g : Plane → Plane) = g.toEquiv :=
  (funext (rigid_affine g)).symm

section
open EndpointGeometry GeometricSubdivision

theorem vector_add (a b c : Plane) : vector a b + vector b c = vector a c := by
  apply Complex.ext <;> simp [vector]

theorem vector_inj (a : Plane) : Function.Injective (vector a) := by
  intro b c h
  exact Prod.ext (sub_left_inj.mp (show b.1-a.1 = c.1-a.1 from congrArg Complex.re h))
    (sub_left_inj.mp (show b.2-a.2 = c.2-a.2 from congrArg Complex.im h))

theorem vector_norm (a b : Plane) : ‖vector a b‖ = Real.sqrt (sqDist a b) := by
  rw [Complex.norm_def,Complex.normSq_apply,sqDist]
  congr 1
  simp only [vector]; ring

theorem vector_edgePoint (a b : Plane) (t : ℝ) :
    vector a (edgePoint a b t) = (t : ℂ) * vector a b := by
  apply Complex.ext <;> simp [vector,edgePoint]

end

namespace Aligned
open ProblemStatement LeafRigidOrientation EndpointGeometry

def coord (p : Plane) : ℂ := ⟨p.1,p.2⟩

theorem coord_injective : Function.Injective coord :=
  fun _ _ h => Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem vector_diff (p q) : vector p q = coord q - coord p := rfl

theorem vector_ne {p q} (ne : p ≠ q) : vector p q ≠ 0 :=
  sub_ne_zero.mpr (coord_injective.ne ne.symm)

theorem vector_size (p q) : ‖vector p q‖ = Real.sqrt (sqDist p q) :=
  vector_norm p q

def axis (g : RigidMotion) := coord (colX g)
def origin (g : RigidMotion) := -coord (g.toEquiv.symm (0,0))

theorem axis_norm (g : RigidMotion) : ‖axis g‖ = 1 := by
  rw [Complex.norm_def,Complex.normSq_apply]
  change Real.sqrt ((colX g).1 * (colX g).1 + (colX g).2 * (colX g).2) = _
  rw [← sq,← sq,(orthonormal g).1,Real.sqrt_one]

theorem affine (g : RigidMotion) (p q : Plane) :
    vector (g.toEquiv p) (g.toEquiv q) =
      axis g * (if orientation g = 1 then vector p q else conj (vector p q)) := by
  obtain ⟨a,b,c⟩ := orthonormal g
  rw [coordinate_affine g p,coordinate_affine g q]
  rcases RigidRayAction.columns _ _ _ _ a b c with ⟨x,y⟩|⟨x,y⟩
  · have plus : orientation g = 1 := by
      unfold orientation AffineSectorTransport.det
      rw [x,y]
      nlinarith only [a]
    rw [if_pos plus]
    apply Complex.ext <;>
      simp only [vector,axis,coord,AffineSectorTransport.affine,Complex.mul_re,Complex.mul_im,
        x,y] <;> ring
  have minus : orientation g ≠ 1 := by
    unfold orientation AffineSectorTransport.det
    rw [x,y]
    nlinarith only [a]
  rw [if_neg minus]
  apply Complex.ext <;>
    simp only [vector,axis,coord,AffineSectorTransport.affine,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,x,y] <;> ring

theorem pulled (g : RigidMotion) (x : Plane) :
    coord (g.toEquiv x) = axis g *
      (if orientation g = 1 then coord x + origin g else conj (coord x + origin g)) := by
  have e := affine g (g.toEquiv.symm (0,0)) x
  rw [Equiv.apply_symm_apply,vector_diff,show coord (0,0) = 0 from rfl,sub_zero,vector_diff] at e
  exact e

variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

theorem edge_rotate {v : ℂ} (h : ‖v‖ = 1) (z w : ℂ) :
    edge l (v*z) (v*w) = edge l z w := by
  by_cases ne : w = z
  · simp [ne]
  rw [edge,← mul_sub,dir_mul h (sub_ne_zero.mpr ne),rotate l h,edge]

theorem edge_conj (z w : ℂ) : edge l (conj z) (conj w) = -edge l z w := by
  by_cases ne : w = z
  · simp [ne]
  rw [edge,← map_sub,dir_conj (sub_ne_zero.mpr ne),reflect,edge]

theorem edge_translate (z w t : ℂ) :
    edge l (z+t) (w+t) =
      edge l z w + form l (dir (w-z)) t w - form l (dir (w-z)) t z := by
  rw [edge,add_sub_add_right_eq_sub,translate,edge]

def value (p q : Plane) := edge l (coord p) (coord q)

def correction (p q : Plane) (t : ℂ) (x : Plane) :=
  form l (dir (vector p q)) t (coord x)

theorem same_corner {a b c : Plane} (h : a ≠ b)
    (mem : DirectedAngle.turn (vector b c) (vector b a) / π ∈ allowed A) (t : ℂ) :
    correction l a b t b = correction l b c t b := by
  have ht := change_frame l mem (dir (vector b c)) t (coord b)
  rw [div_mul_cancel₀ _ Real.pi_ne_zero,dir_turn,vector_diff,← neg_sub,← vector_diff,
    dir_neg (vector_ne h),opposite] at ht
  exact ht

end Aligned
open ProblemStatement LeafRigidOrientation Aligned
variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

/-- Project in the direction of the true edge, relative to a chosen origin. -/
def shifted (o p q : Plane) := Aligned.edge l (coord p - coord o) (coord q - coord o)

theorem shifted_zero : shifted l (0,0) = value l := by
  funext p q
  rw [shifted,show coord (0,0) = 0 from rfl,sub_zero,sub_zero]
  rfl

theorem oriented_shift (g : RigidMotion) (o : Plane) {p q r s : Plane}
    (ends : (r,s) = if orientation g = 1 then (g.toEquiv p,g.toEquiv q) else
      (g.toEquiv q,g.toEquiv p)) :
    shifted l o r s = shifted l (g.toEquiv.symm o) p q := by
  let t := g.toEquiv.symm o
  have pull (x) : coord (g.toEquiv x) - coord o =
      axis g * (if orientation g = 1 then coord x - coord t else conj (coord x - coord t)) := by
    have h := Aligned.affine g t x
    rw [show g.toEquiv t = o from g.toEquiv.apply_symm_apply _,vector_diff,vector_diff] at h
    exact h
  unfold shifted
  by_cases pos : orientation g = 1
  · rw [if_pos pos,Prod.mk.injEq] at ends
    rw [ends.1,ends.2,pull,pull,if_pos pos,if_pos pos,edge_rotate l (axis_norm _)]
  rw [if_neg pos,Prod.mk.injEq] at ends
  rw [ends.1,ends.2,pull,pull,if_neg pos,if_neg pos,edge_rotate l (axis_norm _),
    edge_conj,Aligned.reverse,neg_neg]

theorem Aligned.oriented (g : RigidMotion) {p q r s : Plane}
    (ends : (r,s) = if orientation g = 1 then (g.toEquiv p,g.toEquiv q) else
      (g.toEquiv q,g.toEquiv p)) :
    value l r s = value l p q + correction l p q (origin g) q - correction l p q (origin g) p := by
  rw [← shifted_zero,oriented_shift l g (0,0) ends,shifted_zero]
  unfold shifted value correction origin
  rw [vector_diff,sub_eq_add_neg (coord p),sub_eq_add_neg (coord q),edge_translate]

end
end PolygonDissection.Research.RowGraph
