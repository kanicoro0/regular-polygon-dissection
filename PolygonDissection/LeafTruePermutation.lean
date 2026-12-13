import PolygonDissection.LeafTrueRuns

/-! First return on true corners of a face. The proof compares
forward blocks using the injectivity of the raw permutation, without
reconstructing reverse blocks or assuming global degree two. -/
namespace PolygonDissection.LeafTruePermutation
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelIntervals
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
variable (D : Data n v s Q)

theorem run_internal_not_retained (R : Plane → Prop)
    {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    ∀ j : ℕ, 0 < j → j ≤ k →
      ¬ R (D.start (((D.phi : Occurrence n s → Occurrence n s)^[j]) a)) := by
  induction h with
  | single a =>
    intro j hj hk
    omega
  | @step a l k hmid tail ih =>
    intro j hj hk
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      by_cases hz : j = 0
      · subst j
        change ¬ R (D.start (D.phi a))
        rw [D.phi_endpoint]
        exact hmid
      · exact ih j (by omega) (by omega)

/-- Two blocks starting at retained points and ending at the same
raw cell must have the same start. No assumption on the last finish. -/
theorem retained_start_unique (R : Plane → Prop)
    {a b l : Occurrence n s} {k m : ℕ}
    (ha : R (D.start a)) (hb : R (D.start b))
    (h : Run D R a l k) (g : Run D R b l m) : a = b := by
  have H : ∀ {x y : Occurrence n s} {u w : ℕ},
      R (D.start x) → Run D R x l u → Run D R y l w →
      u ≤ w → x = y := by
    intro x y u w hx hr hs huw
    have hu := run_iterate D R hr
    have hw := run_iterate D R hs
    have hinj : Function.Injective
        ((D.phi : Occurrence n s → Occurrence n s)^[u]) :=
      D.phi.injective.iterate u
    have he : x = ((D.phi : Occurrence n s → Occurrence n s)^[w-u]) y := by
      apply hinj
      rw [hu,← Function.iterate_add_apply]
      have hsum : u + (w-u) = w := by omega
      rw [hsum,hw]
    by_cases hz : u = w
    · simpa [hz] using he
    · exact False.elim ((run_internal_not_retained D R hs (w-u)
        (by omega) (by omega)) (he ▸ hx))
  rcases le_total k m with hkm | hmk
  · exact H ha h g hkm
  · exact (H hb g h hmk).symm

theorem nextTrue_injective : Function.Injective (nextTrue D) := by
  intro a b h
  have hl : trueLast D a = trueLast D b := by
    apply D.phi.injective
    exact congrArg Subtype.val h
  have ho : a.val.1 = b.val.1 :=
    (nextTrue_owner D a).symm.trans
      ((congrArg (fun c : Corner D => c.val.1) h).trans (nextTrue_owner D b))
  have hg := (trueRun_spec D b).1
  rw [← ho,← hl] at hg
  apply Subtype.ext
  exact retained_start_unique D (trueCorner (Q a.val.1))
    a.property (ho.symm ▸ b.property) (trueRun_spec D a).1 hg

theorem nextTrue_bijective : Function.Bijective (nextTrue D) := by
  classical
  letI : Fintype (Corner D) := Fintype.ofFinite _
  exact ⟨nextTrue_injective D,
    Finite.surjective_of_injective (nextTrue_injective D)⟩

def truePerm : Equiv.Perm (Corner D) :=
  Equiv.ofBijective (nextTrue D) (nextTrue_bijective D)

end
end PolygonDissection.LeafTruePermutation
