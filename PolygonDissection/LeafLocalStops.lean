import PolygonDissection.LeafTrueRuns

/-! Local owner-specific stops used by the actual retained boundary readout. -/
namespace PolygonDissection.LeafSynchronizedStops
open ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelCount
open CellKernelIntervals CellKernelRetained
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane} (D : Data n v s Q)

/-- Only the owner of this particular run must satisfy the predicate
implication. Other owners and other parts of the plane are irrelevant. -/
theorem run_change (P R : Plane → Prop) (i : I)
    (himp : ∀ d : Occurrence n s, d.1 = i →
      R (D.finish d) → P (D.finish d))
    {a l : Occurrence n s} {k : ℕ}
    (h : Run D P a l k) (ho : a.1 = i) : Run D R a l k := by
  induction h with
  | single a => exact Run.single a
  | @step a l k hmid tail ih =>
    exact Run.step (fun hr => hmid (himp a ho hr)) (ih ho)

section LocalStops

variable (K : Plane → Prop)
variable (hhit : ∀ i, ∃ a : FaceCell (s i), K (D.start ⟨i,a⟩))

/-- In an augmented retained partition, keep every true corner of
each real owner. The reverse implication is not required: a retained
T-junction may be flat for one of its incident owners. -/
theorem retained_true_run (a : Retained D K)
    (hkeep : ∀ d : Occurrence n s, d.1 = a.val.1 →
      trueCorner (Q d.1) (D.start d) → K (D.start d)) :
    Run D (trueCorner (Q a.val.1)) a.val
      (intervalLast D K hhit a.val) (intervalSteps D K hhit a.val) := by
  apply run_change D K (trueCorner (Q a.val.1)) a.val.1
    _ (interval_spec D K hhit a.val).1 rfl
  intro d hd ht
  rw [← D.phi_endpoint d] at ht ⊢
  apply hkeep (D.phi d) hd
  change trueCorner (Q d.1) (D.start (D.phi d))
  rwa [hd]

/-- The test for a single interval, not a global synchronized-stop
hypothesis. At an omitted ordinary interval the two endpoint stops
are true for that owner. Then first-return uniqueness identifies it
with the actual true edge, even if other intervals meet flat T's. -/
theorem retained_is_true (a : Retained D K)
    (hkeep : ∀ d : Occurrence n s, d.1 = a.val.1 →
      trueCorner (Q d.1) (D.start d) → K (D.start d))
    (ha : trueCorner (Q a.val.1) (D.start a.val))
    (hb : trueCorner (Q a.val.1) (D.finish (intervalLast D K hhit a.val))) :
    trueLast D (⟨a.val,ha⟩ : Corner D) = intervalLast D K hhit a.val := by
  exact (trueRun_unique D ⟨a.val,ha⟩ _ _
    (retained_true_run D K hhit a hkeep) hb).1.symm

end LocalStops
end
end PolygonDissection.LeafSynchronizedStops
