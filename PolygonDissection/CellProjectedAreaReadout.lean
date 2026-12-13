import PolygonDissection.AreaSuccessorPrune
import PolygonDissection.LeafTrueRuns

/-! The projected area telescope reads the actual raw permutation
and its first returns for each owner. Its geometric premise is
collinearity after the scalar map at a skipped join. -/
namespace PolygonDissection.CellProjectedAreaReadout

open ProblemStatement OrientedArea CellOwnerWitness CellFaceOrder DirectedCells
open CellKernelIntervals
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
variable {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
variable (D : Data n v s Q) (R : I → Plane → Prop)
variable (hit : ∀ i, ∃ d : FaceCell (s i), R i (D.start ⟨i,d⟩))

include hit in
theorem first_exists (a : Occurrence n s) :
    ∃ l k, Run D (R a.1) a l k ∧ R a.1 (D.finish l) := by
  rcases a with ⟨i,b⟩
  obtain ⟨c,hc⟩ := hit i
  let last := (D.face i).symm c
  obtain ⟨m,hm⟩ := D.reaches i b last
  apply exists_interval_of_iterate D (R i) ⟨i,b⟩ m
  rw [phi_iterate,hm,← D.phi_endpoint ⟨i,last⟩]
  change R i (D.start ⟨i,D.face i ((D.face i).symm c)⟩)
  simpa only [Equiv.apply_symm_apply] using hc

def firstLast (a : Occurrence n s) : Occurrence n s :=
  (first_exists D R hit a).choose

def firstFinish (a : Occurrence n s) : Plane := D.finish (firstLast D R hit a)

theorem first_spec (a : Occurrence n s) :
    ∃ k, Run D (R a.1) a (firstLast D R hit a) k ∧ R a.1 (firstFinish D R hit a) :=
  (first_exists D R hit a).choose_spec

theorem finish_of_stop (a : Occurrence n s) (h : R (D.phi a).1 (D.start (D.phi a))) :
    firstFinish D R hit a = D.start (D.phi a) := by
  have hf : R a.1 (D.finish a) := by simpa only [D.phi_endpoint] using h
  obtain ⟨k,hr,hs⟩ := first_spec D R hit a
  have eq := (interval_unique D (R a.1) hr hs (Run.single a) hf).1
  rw [firstFinish, eq, D.phi_endpoint]

theorem finish_of_skip (a : Occurrence n s) (h : ¬ R (D.phi a).1 (D.start (D.phi a))) :
    firstFinish D R hit a = firstFinish D R hit (D.phi a) := by
  have hf : ¬ R a.1 (D.finish a) := by simpa only [D.phi_endpoint] using h
  obtain ⟨k,hr,hs⟩ := first_spec D R hit a
  obtain ⟨j,ht,hu⟩ := first_spec D R hit (D.phi a)
  have eq := (interval_unique D (R a.1) hr hs (Run.step hf ht) hu).1
  exact congrArg D.finish eq

theorem finish_at_true_corner (a : LeafCornerOccurrences.Corner D)
    (hR : R a.val.1 = LeafRigidCorners.trueCorner (Q a.val.1)) :
    firstFinish D R hit a.val = D.start (LeafTrueRuns.nextTrue D a).val := by
  obtain ⟨k,hr,hs⟩ := first_spec D R hit a.val
  rw [hR] at hr hs
  have he := (LeafTrueRuns.trueRun_unique D a _ k hr hs).1
  rw [firstFinish,he,LeafTrueRuns.nextTrue_point]

variable {K : Type*} [Field K] [CharZero K]

theorem raw_sum_zero [Fintype (Occurrence n s)] (project : Plane → Point K) :
    (∑ a : Occurrence n s, wedge (project (D.start a)) (project (D.start (D.phi a)))) = 0 := by
  let A (a : Occurrence n s) := wedge (project (D.start a)) (project (D.start (D.phi a)))
  let e : Equiv.Perm (Occurrence n s) :=
    ⟨D.twin, D.twin, D.twin_involutive, D.twin_involutive⟩
  have h (a : Occurrence n s) : A (e a) = - A a := by
    change wedge (project (D.start (D.twin a))) (project (D.start (D.phi (D.twin a)))) =
      -wedge (project (D.start a)) (project (D.start (D.phi a)))
    have hp : D.start (D.twin a) = D.finish a := (D.twin_reverse a).1
    have hq : D.finish (D.twin a) = D.start a := (D.twin_reverse a).2
    simp only [D.phi_endpoint,hp,hq]
    exact wedge_swap _ _
  have he : (∑ a, A a) = -(∑ a, A a) := calc
    _ = ∑ a, A (e a) := (Equiv.sum_comp e A).symm
    _ = ∑ a, - A a := Finset.sum_congr rfl (fun a _ => h a)
    _ = _ := Finset.sum_neg_distrib
  have hz : 2 * (∑ a, A a) = 0 := by rw [two_mul, eq_neg_iff_add_eq_zero.mp he]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem first_stop_sum_zero [Fintype (Occurrence n s)] (project : Plane → Point K)
    (hcol : ∀ a : Occurrence n s, ¬ R (D.phi a).1 (D.start (D.phi a)) →
      wedge (delta (project (D.start (D.phi a))) (project (D.start a)))
        (delta (project (firstFinish D R hit a)) (project (D.start a))) = 0) :
    (∑ a : Occurrence n s, if R a.1 (D.start a) then
      wedge (project (D.start a)) (project (firstFinish D R hit a)) else 0) = 0 := by
  classical
  let stop (a : Occurrence n s) := decide (R a.1 (D.start a))
  have ht := AreaSuccessorPrune.wedge_prune D.phi stop
    (fun a => project (D.start a)) (fun a => project (firstFinish D R hit a))
    (fun a h => congrArg project (finish_of_stop D R hit a (of_decide_eq_true h)))
    (fun a h => congrArg project (finish_of_skip D R hit a (of_decide_eq_false h)))
    (fun a h => hcol a (of_decide_eq_false h))
  simpa only [raw_sum_zero D project, stop, decide_eq_true_eq] using ht.symm

end
end PolygonDissection.CellProjectedAreaReadout

#print axioms PolygonDissection.CellProjectedAreaReadout.first_stop_sum_zero
