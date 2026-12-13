import PolygonDissection.CellKernelIntervals

/-! Draft: propagate labels from the suppressed kernel to the checked
raw connected graph. No independent kernel walk extraction. -/
open Set
namespace PolygonDissection.CellKernelConnectivity
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph
open CellKernelCount CellKernelRetained CellKernelIntervals
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

variable (D : Data n v s Q) (R : Plane → Prop)
  (hhit : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
  (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)

include hdeg

theorem block_at_retained (d : Occurrence n s) (hd : R (D.start d)) :
    blockStart D R hhit d = d :=
  blockStart_unique D R hhit hdeg hd (Run.single (D := D) (R := R) d)

theorem block_at_removed_finish (d : Occurrence n s) (hd : ¬ R (D.finish d)) :
    blockStart D R hhit (D.phi d) = blockStart D R hhit d :=
  blockStart_unique D R hhit hdeg (blockStart_retained D R hhit d)
    (run_snoc D R (blockStart_prefix D R hhit hdeg d) hd)

/-- Reversal takes the block containing d to the block containing twin d.
Their starts are the paired retained kernel darts. -/
theorem block_twin (d : Occurrence n s) :
    (kernelTwin D R hhit
      ⟨blockStart D R hhit d,blockStart_retained D R hhit d⟩).val =
      blockStart D R hhit (D.twin d) := by
  have hrun := run_concat D R (blockStart_prefix D R hhit hdeg d)
    (interval_spec D R hhit d).1
  have he := interval_unique D R hrun (interval_spec D R hhit d).2
    (interval_spec D R hhit (blockStart D R hhit d)).1
    (interval_spec D R hhit (blockStart D R hhit d)).2
  change D.twin (intervalLast D R hhit (blockStart D R hhit d)) =
    D.twin (intervalLast D R hhit (D.twin (D.twin d)))
  rw [D.twin_involutive,← he.1]

/-- The two actual owner labels are preserved through every block,
including through artificial degree-two boundary vertices. -/
theorem block_owners {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    a.1 = l.1 ∧ (D.twin a).1 = (D.twin l).1 :=
  ⟨run_owner D R h,(run_owner D R (run_reverse D R hdeg h)).symm⟩

/-- The exact label-constancy interface needed by the finite classifier.
The caller numbers retained vertices, not a new graph's components. -/
theorem retained_labels_constant {B : Type*} (f : Plane → B)
    (hkernel : ∀ a : Retained D R,
      f (D.start a.val) = f (D.start (kernelTwin D R hhit a).val))
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b)
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (a b : Retained D R) :
    f (D.start a.val) = f (D.start b.val) := by
  let g : Occurrence n s → B := fun d => f (D.start (blockStart D R hhit d))
  have ht (d : Occurrence n s) : g d = g (D.twin d) := by
    have h := hkernel ⟨blockStart D R hhit d,blockStart_retained D R hhit d⟩
    rw [block_twin D R hhit hdeg d] at h
    exact h
  have hs (d : Occurrence n s) : g (D.rho d) = g d := by
    by_cases hr : R (D.start d)
    · change f (D.start (blockStart D R hhit (D.rho d))) =
        f (D.start (blockStart D R hhit d))
      have hr' : R (D.start (D.rho d)) := by rwa [D.rho_start]
      rw [block_at_retained D R hhit hdeg _ hr',
        block_at_retained D R hhit hdeg _ hr,D.rho_start]
    · have hf : ¬ R (D.finish (D.twin d)) := by rwa [twin_finish]
      change f (D.start (blockStart D R hhit (D.phi (D.twin d)))) =
        f (D.start (blockStart D R hhit d))
      rw [block_at_removed_finish D R hhit hdeg _ hf]
      exact (ht d).symm
  have hsame (d e : Occurrence n s) (he : D.start d = D.start e) : g d = g e := by
    obtain ⟨m,hm⟩ := hrot d e he
    have hi (m : ℕ) : g (((D.rho : Occurrence n s → Occurrence n s)^[m]) d) = g d := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',hs,ih]
    have h := hi m
    rw [hm] at h
    exact h.symm
  have lift (p q : Plane)
      (h : Relation.ReflTransGen
        (fun x y : Plane => ∃ d, D.start d = x ∧ D.finish d = y) p q)
      (hp : ∀ d, D.start d = p → g d = g a.val) :
      ∀ e, D.start e = q → g e = g a.val := by
    induction h with
    | refl => exact hp
    | @tail y z _ hstep ih =>
      obtain ⟨d,hd,hf⟩ := hstep
      intro e he
      have hdt : D.start e = D.start (D.twin d) := he.trans (hf.symm.trans (twin_start D d).symm)
      exact (hsame e (D.twin d) hdt).trans ((ht d).symm.trans (ih d hd))
  have h := lift _ _ (hreach a.val b.val)
    (fun d hd => hsame d a.val hd) b.val rfl
  change f (D.start (blockStart D R hhit b.val)) =
    f (D.start (blockStart D R hhit a.val)) at h
  rw [block_at_retained D R hhit hdeg _ b.property,
    block_at_retained D R hhit hdeg _ a.property] at h
  exact h.symm

end
end PolygonDissection.CellKernelConnectivity
