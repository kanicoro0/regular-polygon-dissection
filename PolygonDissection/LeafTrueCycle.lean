import PolygonDissection.LeafTruePermutation

/-! Propagate a predicate through true corners of one actual owner.
The raw face is already known to be one cycle. Skip its flat
occurrences by the existing first-return theorem; no extra cycle
enumeration or true-edge geometry is needed. -/
namespace PolygonDissection.LeafTrueCycle
open ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelIntervals
open LeafTruePermutation
noncomputable section

variable {A : Type*} [Fintype A] {n : A → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : A → Set Plane} (D : Data n v s Q)

theorem prefix_good (P : Corner D → Prop)
    (hstep : ∀ a, P a → P (nextTrue D a)) (a : Corner D)
    (ha : P a) (m : ℕ) :
    ∃ b : Corner D, ∃ k, P b ∧
      Run D (trueCorner (Q b.val.1)) b.val
        (((D.phi : Occurrence n s → Occurrence n s)^[m]) a.val) k := by
  induction m with
  | zero => exact ⟨a,0,ha,Run.single _⟩
  | succ m ih =>
    obtain ⟨b,k,hb,hr⟩ := ih
    let d := ((D.phi : Occurrence n s → Occurrence n s)^[m]) a.val
    change Run D (trueCorner (Q b.val.1)) b.val d k at hr
    rw [Function.iterate_succ_apply']
    change ∃ c : Corner D, ∃ l, P c ∧
      Run D (trueCorner (Q c.val.1)) c.val (D.phi d) l
    by_cases h : trueCorner (Q b.val.1) (D.finish d)
    · have he := (trueRun_unique D b d k hr h).1
      rw [he]
      exact ⟨nextTrue D b,0,hstep b hb,Run.single _⟩
    · exact ⟨b,k+1,hb,run_snoc D _ hr h⟩

/-- A property preserved by nextTrue holds at every true corner of
the same owner once it holds at any one true corner. -/
theorem owner_propagate (P : Corner D → Prop)
    (hstep : ∀ a, P a → P (nextTrue D a))
    (a b : Corner D) (ho : a.val.1 = b.val.1) (ha : P a) : P b := by
  have hreach : ∃ m, ((D.phi : Occurrence n s → Occurrence n s)^[m]) a.val = b.val := by
    rcases a with ⟨⟨i,x⟩,hx⟩
    rcases b with ⟨⟨j,y⟩,hy⟩
    change i = j at ho
    subst j
    obtain ⟨m,hm⟩ := D.reaches i x y
    exact ⟨m,by rw [phi_iterate,hm]⟩
  obtain ⟨m,hm⟩ := hreach
  obtain ⟨c,k,hc,hr⟩ := prefix_good D P hstep a ha m
  rw [hm] at hr
  have he : c.val.1 = b.val.1 := run_owner D _ hr
  have hb : trueCorner (Q c.val.1) (D.start b.val) := he.symm ▸ b.property
  have hcb : c = b := Subtype.ext
    (retained_start_unique D (trueCorner (Q c.val.1))
      c.property hb hr (Run.single b.val))
  exact hcb ▸ hc

end
end PolygonDissection.LeafTrueCycle
