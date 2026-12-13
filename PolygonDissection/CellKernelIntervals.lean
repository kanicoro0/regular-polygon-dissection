import PolygonDissection.CellKernelRetained

/-! Direct retained-face intervals, indexed by the number of transitions.
Recovery draft: not yet typechecked. The underlying raw darts are not
replaced by straight chords; the index retains their actual order. -/

open Set
namespace PolygonDissection.CellKernelIntervals
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph CellKernelCount CellKernelRetained
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

variable (D : Data n v s Q) (R : Plane → Prop)

/-- A raw face block from a to l, with k transitions and k+1 darts.
Every junction strictly before the last dart's finish is removed.
The final finish is not required to be retained until interval_spec. -/
inductive Run : Occurrence n s → Occurrence n s → ℕ → Prop
  | single (a : Occurrence n s) : Run a a 0
  | step {a l : Occurrence n s} {k : ℕ}
      (h : ¬ R (D.finish a)) (tail : Run (D.phi a) l k) :
      Run a l (k+1)

theorem run_iterate {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    ((D.phi : Occurrence n s → Occurrence n s)^[k]) a = l := by
  induction h with
  | single a => rfl
  | step h tail ih =>
    rw [Function.iterate_succ_apply]
    exact ih

theorem run_owner {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    a.1 = l.1 := by
  induction h with
  | single a => rfl
  | step h tail ih => exact ih

theorem run_concat {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    ∀ {b : Occurrence n s} {m : ℕ}, Run D R l b m → Run D R a b (m+k) := by
  induction h with
  | single a =>
    intro b m h
    simpa using h
  | step h tail ih =>
    intro b m hb
    exact Run.step h (ih hb)

theorem run_snoc {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k)
    (hl : ¬ R (D.finish l)) :
    Run D R a (D.phi l) (k+1) := by
  have hh := run_concat D R h (Run.step (D := D) (R := R) hl (Run.single (D.phi l)))
  simpa only [Nat.add_comm] using hh

/-- Local degree two is exactly what lets the opposite face read the
same block in reverse. The transition count is preserved. -/
theorem run_reverse
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)
    {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    Run D R (D.twin l) (D.twin a) k := by
  induction h with
  | single a => exact Run.single _
  | @step a l k hmid tail ih =>
    have hr : ¬ R (D.start (D.phi a)) := by rwa [D.phi_endpoint]
    have hlast : ¬ R (D.finish (D.twin (D.phi a))) := by rwa [twin_finish]
    have hh := run_snoc D R ih hlast
    rw [reverse_step D a (D.phi a) rfl (hdeg _ hr)] at hh
    exact hh

/-- A block that ends at a retained finish cannot be extended or
shortened to a different first retained finish. -/
theorem interval_unique {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    R (D.finish l) → ∀ {l' : Occurrence n s} {k' : ℕ},
      Run D R a l' k' → R (D.finish l') → l = l' ∧ k = k' := by
  induction h with
  | single a =>
    intro hl l' k' h' hl'
    cases h' with
    | single => exact ⟨rfl,rfl⟩
    | step hmid tail => exact (hmid hl).elim
  | step hmid tail ih =>
    intro hl l' k' h' hl'
    cases h' with
    | single => exact (hmid hl').elim
    | step hmid' tail' =>
      obtain ⟨he,hk⟩ := ih hl tail' hl'
      exact ⟨he,congrArg Nat.succ hk⟩

theorem exists_interval_of_iterate (a : Occurrence n s) (m : ℕ)
    (hm : R (D.finish (((D.phi : Occurrence n s → Occurrence n s)^[m]) a))) :
    ∃ l k, Run D R a l k ∧ R (D.finish l) := by
  classical
  induction m generalizing a with
  | zero => exact ⟨a,0,Run.single a,hm⟩
  | succ m ih =>
    by_cases ha : R (D.finish a)
    · exact ⟨a,0,Run.single a,ha⟩
    · rw [Function.iterate_succ_apply] at hm
      obtain ⟨l,k,hk,hl⟩ := ih (D.phi a) hm
      exact ⟨l,k+1,Run.step ha hk,hl⟩

theorem phi_iterate (i : I) (a : FaceCell (s i)) (m : ℕ) :
    ((D.phi : Occurrence n s → Occurrence n s)^[m]) ⟨i,a⟩ =
      ⟨i,((D.face i : FaceCell (s i) → FaceCell (s i))^[m]) a⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rfl

variable (hhit : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))

include hhit in
theorem interval_exists (a : Occurrence n s) :
    ∃ l k, Run D R a l k ∧ R (D.finish l) := by
  rcases a with ⟨i,a⟩
  obtain ⟨b,hb⟩ := hhit i
  let p := (D.face i).symm b
  obtain ⟨m,hm⟩ := D.reaches i a p
  apply exists_interval_of_iterate D R ⟨i,a⟩ m
  rw [phi_iterate,hm,← D.phi_endpoint ⟨i,p⟩]
  change R (D.start ⟨i,D.face i ((D.face i).symm b)⟩)
  simpa only [Equiv.apply_symm_apply] using hb

/-- Choice is on a uniquely determined finite interval, not on an
independent geometric realization or a new cut graph. -/
def intervalLast (a : Occurrence n s) : Occurrence n s :=
  Classical.choose (interval_exists D R hhit a)

def intervalSteps (a : Occurrence n s) : ℕ :=
  Classical.choose (Classical.choose_spec (interval_exists D R hhit a))

theorem interval_spec (a : Occurrence n s) :
    Run D R a (intervalLast D R hhit a) (intervalSteps D R hhit a) ∧
      R (D.finish (intervalLast D R hhit a)) :=
  Classical.choose_spec (Classical.choose_spec (interval_exists D R hhit a))

/-- Each raw dart belongs to the interval whose start is the twin of
the end of the backward interval. This supplies a block label without
constructing a second path enumeration. -/
def blockStart (d : Occurrence n s) : Occurrence n s :=
  D.twin (intervalLast D R hhit (D.twin d))

theorem blockStart_retained (d : Occurrence n s) :
    R (D.start (blockStart D R hhit d)) := by
  unfold blockStart
  rw [twin_start]
  exact (interval_spec D R hhit (D.twin d)).2

theorem blockStart_prefix
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)
    (d : Occurrence n s) :
    Run D R (blockStart D R hhit d) d (intervalSteps D R hhit (D.twin d)) := by
  have h := run_reverse D R hdeg (interval_spec D R hhit (D.twin d)).1
  rw [D.twin_involutive] at h
  exact h

theorem blockStart_unique
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)
    {a d : Occurrence n s} {k : ℕ} (ha : R (D.start a))
    (h : Run D R a d k) :
    blockStart D R hhit d = a := by
  have hr := run_reverse D R hdeg h
  have hf : R (D.finish (D.twin a)) := by rwa [twin_finish]
  have he := interval_unique D R hr hf (interval_spec D R hhit (D.twin d)).1
    (interval_spec D R hhit (D.twin d)).2
  unfold blockStart
  rw [← he.1,D.twin_involutive]

abbrev Retained := {d : Occurrence n s // R (D.start d)}

def kernelTwin (a : Retained D R) : Retained D R :=
  ⟨D.twin (intervalLast D R hhit a.val),
    by rw [twin_start]; exact (interval_spec D R hhit a.val).2⟩

theorem kernelTwin_involutive
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2) :
    Function.Involutive (kernelTwin D R hhit) := by
  intro a
  have hr := run_reverse D R hdeg (interval_spec D R hhit a.val).1
  have hf : R (D.finish (D.twin a.val)) := by rw [twin_finish]; exact a.property
  have he := interval_unique D R hr hf
    (interval_spec D R hhit (kernelTwin D R hhit a).val).1
    (interval_spec D R hhit (kernelTwin D R hhit a).val).2
  apply Subtype.ext
  change D.twin (intervalLast D R hhit (kernelTwin D R hhit a).val) = a.val
  rw [← he.1,D.twin_involutive]

theorem kernelTwin_other (a : Retained D R) :
    (kernelTwin D R hhit a).val.1 ≠ a.val.1 := by
  intro h
  have ho := run_owner D R (interval_spec D R hhit a.val).1
  exact D.twin_other _ (h.trans ho)

def kernelRho : Equiv.Perm (Retained D R) where
  toFun a := ⟨D.rho a.val,by rw [D.rho_start]; exact a.property⟩
  invFun a := ⟨D.rho.symm a.val,by
    rw [← D.rho_start (D.rho.symm a.val),Equiv.apply_symm_apply]
    exact a.property⟩
  left_inv a := Subtype.ext (D.rho.symm_apply_apply a.val)
  right_inv a := Subtype.ext (D.rho.apply_symm_apply a.val)

/-- The successor of a retained block is the original face successor
of its last raw dart. This is precisely rho_R ∘ twin_R. -/
theorem kernel_successor (a : Retained D R) :
    (kernelRho D R (kernelTwin D R hhit a)).val =
      D.phi (intervalLast D R hhit a.val) := by
  change D.phi (D.twin (D.twin (intervalLast D R hhit a.val))) = _
  rw [D.twin_involutive]

end
end PolygonDissection.CellKernelIntervals
