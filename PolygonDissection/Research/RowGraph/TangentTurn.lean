import PolygonDissection.Research.RowGraph.Aligned
import PolygonDissection.Research.RowGraph.VisualAngle

/-! # The theorem on turning tangents for a polygonal Jordan curve

The input is an injective vertex cycle, with distinct sides meeting
only at common endpoints. Flat vertices are welcome. We do not assume
convexity, orientation, a triangulation or a point in the interior.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open DirectedAngle Equiv Finset
open scoped Classical BigOperators Real
noncomputable section

variable {X : Type*} {σ : Perm X} {p : X → ℂ}

/-- Signed change of direction at i, in radians. -/
def bend (σ : Perm X) (p : X → ℂ) (i : X) :=
  swing (p i - p (σ.symm i)) (p (σ i) - p i)

open Aligned in
theorem dir_swing {u v : ℂ} (ne : u ≠ 0) : dir v = rot (swing u v) * dir u := by
  have e := dir_turn v (-u)
  rw [dir_neg ne] at e
  rw [swing,sub_eq_add_neg,rot_add,rot_neg,rot_pi,neg_one_mul,neg_mul,← mul_neg,← e,
    ← mul_assoc,unit_cancel (rot_norm _),one_mul]

def angle (σ : Perm X) (p : X → ℂ) (i j : X) :=
  if i = j ∨ i = σ j then (0:ℝ) else visual (p i) (p j) (p (σ j))

structure Simple (σ : Perm X) (p : X → ℂ) : Prop where
  inj : Function.Injective p
  step : ∀ i, σ i ≠ i
  meet : ∀ i j, i ≠ j → ∀ z ∈ segment ℝ (p i) (p (σ i)),
    z ∈ segment ℝ (p j) (p (σ j)) →
    (z = p i ∨ z = p (σ i)) ∧ (z = p j ∨ z = p (σ j))

namespace Simple
variable (h : Simple σ p)
include h

theorem no_two (i) : σ (σ i) ≠ i := by
  intro e
  let z := (2:ℝ)⁻¹ • p i + (2:ℝ)⁻¹ • p (σ i)
  have m : z ∈ segment ℝ (p i) (p (σ i)) :=
    ⟨2⁻¹,2⁻¹,by norm_num,by norm_num,by norm_num,rfl⟩
  have u : z ∈ segment ℝ (p (σ i)) (p (σ (σ i))) := by rwa [e,segment_symm]
  have t : (2:ℝ) • z = p i + p (σ i) := by simp [z,smul_add,smul_smul]
  apply h.step i
  apply h.inj
  rcases (h.meet i (σ i) (h.step i).symm z m u).1 with a|a <;>
    rw [a,two_smul] at t <;> exact (by first | exact (add_left_cancel t).symm | exact add_right_cancel t)

theorem joint (i) :
    angle σ p i (σ i) + angle σ p (σ (σ i)) i = bend σ p (σ i) := by
  have h₁ := h.inj.ne (h.step i).symm
  have h₂ := h.inj.ne (h.step (σ i))
  have h₃ := h.inj.ne (h.no_two i)
  simp only [angle,bend,Equiv.symm_apply_apply,if_neg,not_or,ne_eq,h.step i, h.step (σ i),
    h.no_two i,(h.step i).symm,(h.no_two i).symm,or_self,↓reduceIte]
  apply junction (straight_test h₁ h₂ ?_)
  intro z a b
  obtain ⟨x,y⟩ := h.meet i (σ i) (h.step i).symm z a b
  exact x.resolve_left (fun e => h₃ (e.symm.trans (y.resolve_left
    (fun f => h₁ (e.symm.trans f)))).symm)

theorem differences (i j) :
    angle σ p i j - angle σ p (σ i) j - (if σ i = j then bend σ p j else 0) =
      angle σ p j i - angle σ p (σ j) i - (if σ j = i then bend σ p i else 0) := by
  by_cases e : i = j
  · rw [e]
  by_cases a : σ i = j
  · subst j
    rw [if_pos rfl,if_neg (h.no_two i),← h.joint]
    simp only [angle,or_true,true_or,if_true]
    ring
  by_cases b : σ j = i
  · subst i
    rw [if_pos rfl,if_neg (h.no_two j),← h.joint]
    simp only [angle,or_true,true_or,if_true]
    ring
  have dis : Disjoint (segment ℝ (p i) (p (σ i))) (segment ℝ (p j) (p (σ j))) := by
    apply Set.disjoint_left.mpr
    intro z u v
    obtain ⟨x,y⟩ := h.meet i j e z u v
    rcases x with rfl|rfl <;> rcases y with f|f <;> first
      | exact e (h.inj f)
      | exact a (h.inj f)
      | exact b (h.inj f).symm
      | exact e (σ.injective (h.inj f))
  simp only [angle,e,Ne.symm e,a,b,Ne.symm a,Ne.symm b,σ.injective.ne e,σ.injective.ne (Ne.symm e),
    or_self,↓reduceIte,sub_zero]
  exact reciprocity dis

variable [Fintype X]

theorem fan (cyc : σ.IsCycleOn (↑(univ : Finset X))) (b : X) :
    ∑ i, bend σ p i = 2 * (bend σ p b + ∑ j, angle σ p b j) :=
  chord_sum cyc b h.step _ _ (by simp [angle]) (by simp [angle]) h.differences

omit h in
/-- Choose the leftmost of the lowest vertices. All other
directions from it have argument in [0, π). -/
theorem support [Nonempty X] (p : X → ℂ) :
    ∃ b, ∀ j, 0 ≤ (p j - p b).arg ∧ (p j - p b).arg < π := by
  obtain ⟨r,_,m⟩ := exists_min_image univ (fun i => (p i).im) univ_nonempty
  let s := univ.filter fun i => (p i).im = (p r).im
  obtain ⟨b,q,n⟩ := exists_min_image s (fun i => (p i).re)
    ⟨r,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨b,fun j => ?_⟩
  have t := (mem_filter.mp q).2
  have v := m j (mem_univ j)
  refine ⟨Complex.arg_nonneg_iff.mpr (by simp [t,v]),(Complex.arg_le_pi _).lt_of_ne ?_⟩
  intro eq
  obtain ⟨e,g⟩ := Complex.arg_eq_pi_iff.mp eq
  rw [Complex.sub_re] at e
  rw [Complex.sub_im,sub_eq_zero] at g
  exact not_lt.mpr (n j (mem_filter.mpr ⟨mem_univ _,g.trans t⟩)) (sub_neg.mp e)

theorem fan_value {b : X}
    (top : ∀ j, 0 ≤ (p j - p b).arg ∧ (p j - p b).arg < π) :
    ∑ j, angle σ p b j = (p (σ.symm b)-p b).arg - (p (σ b)-p b).arg := by
  let a (j) := (p j - p b).arg
  have e (j) : angle σ p b j =
      (if σ j = b then a (σ.symm b) else a (σ j)) - (if j = b then a (σ b) else a j) := by
    by_cases i : j = b
    · subst j
      simp [angle,h.step]
    by_cases j' : σ j = b
    · have sj : σ.symm b = j := σ.symm_apply_eq.mpr j'.symm
      simp [angle,i,j',sj]
    rw [angle,if_neg (not_or.mpr ⟨Ne.symm i,Ne.symm j'⟩),if_neg i,if_neg j']
    exact swing_arg (sub_ne_zero.mpr (h.inj.ne i)) (by linarith [top (σ j),top j])
      (by linarith [top (σ j),top j])
  rw [sum_congr rfl (fun i _ => e i),sum_sub_distrib,Equiv.sum_comp σ
    (fun j => if j = b then a (σ.symm b) else a j),← sum_sub_distrib]
  rw [sum_eq_single b]
  · simp [a]
  · intro j _ n
    simp [n]
  simp

/-- The total signed angle is one full turn, in either direction. -/
theorem total_turn [Nonempty X] (cyc : σ.IsCycleOn (↑(univ : Finset X))) :
    |∑ i, bend σ p i| = 2 * π := by
  obtain ⟨b,t⟩ := support p
  rw [h.fan cyc b,h.fan_value t,bend,swing,neg_sub,turn]
  split
  · rw [show ∀ x y : ℝ, π - (x - y + 2*π) + (x-y) = -π by intros;ring]
    rw [mul_neg,abs_neg,abs_of_pos (by positivity)]
  rw [add_zero,sub_add_cancel,abs_of_pos (by positivity)]

end Simple


end
end PolygonDissection.Research.RowGraph.Secant
