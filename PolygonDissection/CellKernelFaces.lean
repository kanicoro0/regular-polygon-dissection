import PolygonDissection.CellKernelConnectivity

/-! Face orbits of the suppressed kernel, via the raw block projection.
Draft pending target build and audit. -/
namespace PolygonDissection.CellKernelFaces
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph
open CellKernelCount CellKernelRetained CellKernelIntervals CellKernelConnectivity
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
variable (D : Data n v s Q) (R : Plane → Prop)
  (hhit : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
  (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)

def project (d : Occurrence n s) : Retained D R :=
  ⟨blockStart D R hhit d,blockStart_retained D R hhit d⟩

def next (a : Retained D R) : Retained D R :=
  kernelRho D R (kernelTwin D R hhit a)

include hdeg in
theorem project_retained (a : Retained D R) :
    project D R hhit a.val = a := by
  apply Subtype.ext
  exact block_at_retained D R hhit hdeg _ a.property

include hdeg in
theorem project_owner (d : Occurrence n s) :
    (project D R hhit d).val.1 = d.1 :=
  run_owner D R (blockStart_prefix D R hhit hdeg d)

theorem next_owner (a : Retained D R) :
    (next D R hhit a).val.1 = a.val.1 := by
  change (kernelRho D R (kernelTwin D R hhit a)).val.1 = a.val.1
  rw [kernel_successor]
  exact (run_owner D R (interval_spec D R hhit a.val).1).symm

include hdeg in
theorem next_bijective : Function.Bijective (next D R hhit) :=
  (kernelRho D R).bijective.comp (kernelTwin_involutive D R hhit hdeg).bijective

include hdeg in
theorem project_step (d : Occurrence n s) :
    project D R hhit (D.phi d) = project D R hhit d ∨
      project D R hhit (D.phi d) = next D R hhit (project D R hhit d) := by
  by_cases h : R (D.finish d)
  · right
    have hr : R (D.start (D.phi d)) := by rwa [D.phi_endpoint]
    have he := interval_unique D R (blockStart_prefix D R hhit hdeg d) h
      (interval_spec D R hhit (blockStart D R hhit d)).1
      (interval_spec D R hhit (blockStart D R hhit d)).2
    apply Subtype.ext
    change blockStart D R hhit (D.phi d) =
      (kernelRho D R (kernelTwin D R hhit (project D R hhit d))).val
    rw [block_at_retained D R hhit hdeg _ hr,kernel_successor]
    change D.phi d = D.phi (intervalLast D R hhit (blockStart D R hhit d))
    rw [← he.1]
  · left
    apply Subtype.ext
    exact block_at_removed_finish D R hhit hdeg d h

include hdeg in
theorem project_iterate (d : Occurrence n s) (m : ℕ) :
    ∃ k, ((next D R hhit)^[k]) (project D R hhit d) =
      project D R hhit (((D.phi : Occurrence n s → Occurrence n s)^[m]) d) := by
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases project_step D R hhit hdeg
      (((D.phi : Occurrence n s → Occurrence n s)^[m]) d) with h|h
    · exact ⟨k,hk.trans h.symm⟩
    · exact ⟨k+1,by rw [Function.iterate_succ_apply',hk,← h]⟩

include hdeg in
/-- The suppressed face orbits are precisely the original owner labels.
In particular no extra cycles can be created by suppression. -/
theorem reaches_iff_owner (a b : Retained D R) :
    (∃ k, ((next D R hhit)^[k]) a = b) ↔ a.val.1 = b.val.1 := by
  constructor
  · rintro ⟨k,hk⟩
    have hi (m : ℕ) : (((next D R hhit)^[m]) a).val.1 = a.val.1 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',next_owner,ih]
    exact (hi k).symm.trans (congrArg (fun x : Retained D R => x.val.1) hk)
  · intro h
    have hr : ∃ m, ((D.phi : Occurrence n s → Occurrence n s)^[m]) a.val = b.val := by
      rcases a with ⟨⟨i,x⟩,ha⟩
      rcases b with ⟨⟨j,y⟩,hb⟩
      change i = j at h
      subst j
      obtain ⟨m,hm⟩ := D.reaches i x y
      exact ⟨m,by rw [phi_iterate,hm]⟩
    obtain ⟨m,hm⟩ := hr
    obtain ⟨k,hk⟩ := project_iterate D R hhit hdeg a.val m
    rw [hm,project_retained D R hhit hdeg a,project_retained D R hhit hdeg b] at hk
    exact ⟨k,hk⟩

theorem face_vertex_injective (a b : Retained D R)
    (ho : a.val.1 = b.val.1) (hs : D.start a.val = D.start b.val) : a = b :=
  Subtype.ext (same_start_owner D _ _ hs ho)

include hhit in
/-- A retained-face representative exists for every actual owner. -/
theorem owner_surjective :
    Function.Surjective (fun a : Retained D R => a.val.1) := by
  intro i
  obtain ⟨b,hb⟩ := hhit i
  exact ⟨⟨⟨i,b⟩,hb⟩,rfl⟩

end
end PolygonDissection.CellKernelFaces
