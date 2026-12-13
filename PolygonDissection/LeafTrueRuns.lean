import PolygonDissection.LeafCornerOccurrences
import PolygonDissection.CellKernelIntervals

/-! Stop the retained raw face traversal at the next intrinsic corner of
the SAME owner. A flat corner of one piece may be a branch of the whole
cut graph. No degree-two hypothesis or twin reversal is used here. -/
namespace PolygonDissection.LeafTrueRuns
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelIntervals
noncomputable section

variable {A : Type*} [Fintype A] {n : A → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : A → Set Plane}
variable (D : Data n v s Q)

theorem trueRun_exists (a : Corner D) :
    ∃ l k, Run D (trueCorner (Q a.val.1)) a.val l k ∧
      trueCorner (Q a.val.1) (D.finish l) := by
  rcases a with ⟨⟨i,a⟩,ha⟩
  change trueCorner (Q i) (D.start ⟨i,a⟩) at ha
  let p := (D.face i).symm a
  obtain ⟨m,hm⟩ := D.reaches i a p
  apply exists_interval_of_iterate D (trueCorner (Q i)) ⟨i,a⟩ m
  rw [phi_iterate,hm,← D.phi_endpoint ⟨i,p⟩]
  change trueCorner (Q i) (D.start ⟨i,D.face i ((D.face i).symm a)⟩)
  simpa only [Equiv.apply_symm_apply] using ha

def trueLast (a : Corner D) : Occurrence n s :=
  Classical.choose (trueRun_exists D a)

def trueSteps (a : Corner D) : ℕ :=
  Classical.choose (Classical.choose_spec (trueRun_exists D a))

theorem trueRun_spec (a : Corner D) :
    Run D (trueCorner (Q a.val.1)) a.val (trueLast D a) (trueSteps D a) ∧
      trueCorner (Q a.val.1) (D.finish (trueLast D a)) :=
  Classical.choose_spec (Classical.choose_spec (trueRun_exists D a))

theorem trueRun_unique (a : Corner D) (l : Occurrence n s) (k : ℕ)
    (hr : Run D (trueCorner (Q a.val.1)) a.val l k)
    (hf : trueCorner (Q a.val.1) (D.finish l)) :
    l = trueLast D a ∧ k = trueSteps D a :=
  interval_unique D (trueCorner (Q a.val.1)) hr hf
    (trueRun_spec D a).1 (trueRun_spec D a).2

def nextTrue (a : Corner D) : Corner D := by
  refine ⟨D.phi (trueLast D a),?_⟩
  have ho := run_owner D (trueCorner (Q a.val.1)) (trueRun_spec D a).1
  change trueCorner (Q (trueLast D a).1) (D.start (D.phi (trueLast D a)))
  rw [← ho,D.phi_endpoint]
  exact (trueRun_spec D a).2

theorem nextTrue_owner (a : Corner D) :
    (nextTrue D a).val.1 = a.val.1 := by
  change (trueLast D a).1 = a.val.1
  exact (run_owner D (trueCorner (Q a.val.1)) (trueRun_spec D a).1).symm

theorem nextTrue_point (a : Corner D) :
    D.start (nextTrue D a).val = D.finish (trueLast D a) :=
  D.phi_endpoint (trueLast D a)

end
end PolygonDissection.LeafTrueRuns
