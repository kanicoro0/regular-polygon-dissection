import PolygonDissection.TargetDiagonalEndpoint
import PolygonDissection.DirectedAngle

/-! The actual RigidMotion acts on difference vectors by a unit
complex multiplier, with or without conjugation. Use the already
verified affine combination and polarization lemmas. Draft. -/
namespace PolygonDissection.RigidRayAction
open ProblemStatement TargetAcuteCone TargetDiagonalEndpoint DirectedAngle
open scoped ComplexConjugate
noncomputable section

def displacement (x p : Plane) : ℂ := ⟨x.1-p.1,x.2-p.2⟩

/-- Orthogonal columns of unit length differ by a signed quarter turn. -/
theorem columns (a b c d : ℝ)
    (hu : a^2+b^2=1) (hv : c^2+d^2=1) (ho : a*c+b*d=0) :
    (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  let e := a*d-b*c
  have he : e^2=1 := by
    calc
      e^2 = (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 := by dsimp [e]; ring
      _ = 1 := by rw [hu,hv,ho]; norm_num
  have hc : c = -e*b := by
    calc
      c = c*(a^2+b^2) := by rw [hu,mul_one]
      _ = a*(a*c+b*d)-b*e := by dsimp [e]; ring
      _ = -e*b := by rw [ho]; ring
  have hd : d = e*a := by
    calc
      d = d*(a^2+b^2) := by rw [hu,mul_one]
      _ = b*(a*c+b*d)+a*e := by dsimp [e]; ring
      _ = e*a := by rw [ho]; ring
  have hfactor : (e-1)*(e+1)=0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hfactor with h|h
  · have h' : e=1 := by linarith
    exact Or.inl ⟨by rw [hc,h']; ring,by rw [hd,h']; ring⟩
  · have h' : e=-1 := by linarith
    exact Or.inr ⟨by rw [hc,h']; ring,by rw [hd,h']; ring⟩

/-- One common multiplier and reflection bit work for all endpoints
at the chosen base point. This is derived from the original distance
law, rather than an extra orientation assumption. -/
theorem action_at (f : RigidMotion) (p : Plane) :
    ∃ q : ℂ, ‖q‖=1 ∧
      ((∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p)=
        q*displacement x p) ∨
       (∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p)=
        q*conj (displacement x p))) := by
  let e : Plane := (p.1+1,p.2)
  let g : Plane := (p.1,p.2+1)
  let U := diff (f.toEquiv e) (f.toEquiv p)
  let V := diff (f.toEquiv g) (f.toEquiv p)
  have hu : U.1^2+U.2^2=1 := by
    have h := rigid_dot f e e p
    change U.1*U.1+U.2*U.2=dot (diff e p) (diff e p) at h
    dsimp [dot,diff,e] at h
    nlinarith
  have hv : V.1^2+V.2^2=1 := by
    have h := rigid_dot f g g p
    change V.1*V.1+V.2*V.2=dot (diff g p) (diff g p) at h
    dsimp [dot,diff,g] at h
    nlinarith
  have ho : U.1*V.1+U.2*V.2=0 := by
    have h := rigid_dot f e g p
    change U.1*V.1+U.2*V.2=dot (diff e p) (diff g p) at h
    dsimp [dot,diff,e,g] at h
    nlinarith
  let q : ℂ := ⟨U.1,U.2⟩
  have hq : ‖q‖=1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (U.1*U.1+U.2*U.2)=1
    rw [show U.1*U.1+U.2*U.2=1 by nlinarith only [hu],Real.sqrt_one]
  have hlin (x : Plane) : diff (f.toEquiv x) (f.toEquiv p)=
      combo U V (x.1-p.1) (x.2-p.2) := by
    apply rigid_combo f x e g p
    apply Prod.ext <;> dsimp [diff,combo,e,g] <;> ring
  refine ⟨q,hq,?_⟩
  rcases columns U.1 U.2 V.1 V.2 hu hv ho with h|h
  · left
    intro x
    have hx := congrArg Prod.fst (hlin x)
    have hy := congrArg Prod.snd (hlin x)
    change (f.toEquiv x).1-(f.toEquiv p).1 =
      (x.1-p.1)*U.1+(x.2-p.2)*V.1 at hx
    change (f.toEquiv x).2-(f.toEquiv p).2 =
      (x.1-p.1)*U.2+(x.2-p.2)*V.2 at hy
    rw [h.1] at hx
    rw [h.2] at hy
    apply Complex.ext
    · change (f.toEquiv x).1-(f.toEquiv p).1 =
        U.1*(x.1-p.1)-U.2*(x.2-p.2)
      linarith only [hx]
    · change (f.toEquiv x).2-(f.toEquiv p).2 =
        U.1*(x.2-p.2)+U.2*(x.1-p.1)
      linarith only [hy]
  · right
    intro x
    have hx := congrArg Prod.fst (hlin x)
    have hy := congrArg Prod.snd (hlin x)
    change (f.toEquiv x).1-(f.toEquiv p).1 =
      (x.1-p.1)*U.1+(x.2-p.2)*V.1 at hx
    change (f.toEquiv x).2-(f.toEquiv p).2 =
      (x.1-p.1)*U.2+(x.2-p.2)*V.2 at hy
    rw [h.1] at hx
    rw [h.2] at hy
    apply Complex.ext
    · change (f.toEquiv x).1-(f.toEquiv p).1 =
        U.1*(x.1-p.1)-U.2*(-(x.2-p.2))
      linarith only [hx]
    · change (f.toEquiv x).2-(f.toEquiv p).2 =
        U.1*(-(x.2-p.2))+U.2*(x.1-p.1)
      linarith only [hy]

/-- Numerical angle transport once the two actual boundary rays
have been matched in the proper orientation. Radial lengths may
differ on the two common subdivisions. -/
theorem turn_matched (q u v U V : ℂ) (hq : q≠0) (hu : u≠0) (hv : v≠0)
    (h : (∃ a b : ℝ, 0<a ∧ 0<b ∧ U=(a:ℂ)*(q*u) ∧ V=(b:ℂ)*(q*v)) ∨
      (∃ a b : ℝ, 0<a ∧ 0<b ∧ U=(a:ℂ)*(q*conj v) ∧ V=(b:ℂ)*(q*conj u))) :
    turn U V=turn u v := by
  rcases h with ⟨a,b,ha,hb,hU,hV⟩|⟨a,b,ha,hb,hU,hV⟩
  · rw [hU,hV,turn_positive_scale _ _ a b ha hb,turn_mul q u v hq hu hv]
  · rw [hU,hV,turn_positive_scale _ _ a b ha hb,
      turn_mul q (conj v) (conj u) hq (by simpa using hv) (by simpa using hu),
      turn_conj u v]

end
end PolygonDissection.RigidRayAction
