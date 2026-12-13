import PolygonDissection.CellKernelCount

/-! Recovery draft for the cut argument. Requires Lean verification. -/
open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelPorts
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph CellKernelCount
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : Fintype (Occurrence n s) := Fintype.ofFinite _

variable (D : Data n v s Q)

/-- Leaving a vertex subset along a face must be followed by an entry
along the same face. This only uses the already checked face orbit. -/
theorem face_cut_return (R : Plane → Prop) (d : Occurrence n s)
    (hs : R (D.start d)) (hf : ¬ R (D.finish d)) :
    ∃ e : Occurrence n s, e.1 = d.1 ∧ ¬ R (D.start e) ∧ R (D.finish e) := by
  classical
  by_contra h
  have hstep (a : FaceCell (s d.1)) (ha : ¬ R (D.start ⟨d.1,a⟩)) :
      ¬ R (D.start ⟨d.1,D.face d.1 a⟩) := by
    intro hb
    apply h
    refine ⟨⟨d.1,a⟩,rfl,ha,?_⟩
    change R (D.start (D.phi ⟨d.1,a⟩)) at hb
    simpa only [D.phi_endpoint] using hb
  let a := D.face d.1 d.2
  have ha : ¬ R (D.start ⟨d.1,a⟩) := by
    change ¬ R (D.start (D.phi d))
    simpa only [D.phi_endpoint] using hf
  have hi (m : ℕ) :
      ¬ R (D.start ⟨d.1,((D.face d.1 : FaceCell (s d.1) → FaceCell (s d.1))^[m]) a⟩) := by
    induction m with
    | zero => exact ha
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  obtain ⟨m,hm⟩ := D.reaches d.1 a d.2
  have hh := hi m
  rw [hm] at hh
  exact hh hs

/-- Any directed walk from inside a vertex subset to outside has a
leaving dart. No simple-path extraction is required. -/
theorem walk_cut (R : Plane → Prop) {p q : Plane}
    (h : Relation.ReflTransGen
      (fun x y : Plane => ∃ d, D.start d = x ∧ D.finish d = y) p q)
    (hp : R p) (hq : ¬ R q) :
    ∃ d : Occurrence n s, R (D.start d) ∧ ¬ R (D.finish d) := by
  classical
  by_contra hnone
  have lift (x y : Plane)
      (hw : Relation.ReflTransGen
        (fun x y : Plane => ∃ d, D.start d = x ∧ D.finish d = y) x y)
      (hx : R x) : R y := by
    induction hw with
    | refl => exact hx
    | @tail y z _ hstep ih =>
      obtain ⟨d,hd,hf⟩ := hstep
      by_contra hz
      apply hnone
      exact ⟨d,by rw [hd]; exact ih,by rw [hf]; exact hz⟩
  exact hq (lift p q h hp)

section Exterior
variable {A : Type*} [Fintype A]
  {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : Option A → Set Plane}
  (D' : Data n' v' s' Q')

/-- A cut edge cannot be an exterior edge: both endpoints of every
exterior-owned dart lie on the exterior face. -/
theorem cut_port (d : Occurrence n' s')
    (hf : ¬ onExterior D' (D'.finish d)) :
    d.1 ≠ none ∧ (D'.twin d).1 ≠ none := by
  constructor
  · intro h
    exact hf ⟨D'.phi d,D'.phi_endpoint d,h⟩
  · intro h
    exact hf ⟨D'.twin d,twin_start D' d,h⟩

/-- Count ports by outgoing darts rather than by vertices. The two
endpoints of an internal edge lying on the boundary count separately. -/
theorem bCount_darts (V' : Finset Plane)
    (hends : ∀ d, D'.start d ∈ V') :
    bCount D' V' = ∑ d : Occurrence n' s',
      if onExterior D' (D'.start d) ∧ d.1 ≠ none ∧ (D'.twin d).1 ≠ none then 1 else 0 := by
  classical
  unfold bCount ports
  have hmove (p : ↥V') :
      (if onExterior D' p.val then
        (∑ d : Occurrence n' s', if D'.start d = p.val ∧ d.1 ≠ none ∧
          (D'.twin d).1 ≠ none then (1 : ℕ) else 0) else 0) =
      ∑ d : Occurrence n' s', if onExterior D' p.val ∧ D'.start d = p.val ∧
        d.1 ≠ none ∧ (D'.twin d).1 ≠ none then 1 else 0 := by
    by_cases h : onExterior D' p.val <;> simp [h]
  simp_rw [hmove]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  let p₀ : ↥V' := ⟨D'.start d,hends d⟩
  rw [Finset.sum_eq_single p₀]
  · simp [p₀]
  · intro b _ hb
    have hne : D'.start d ≠ b.val := fun h => hb (Subtype.ext h.symm)
    simp [hne]
  · simp

/-- The lower bound does not require vertex-deleted connectivity or a
general theorem on bridges. One cut edge and its same-face return give
two different outgoing ports. -/
theorem two_ports (V' : Finset Plane)
    (hends : ∀ d, D'.start d ∈ V')
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D'.start d = p ∧ D'.finish d = q)
      (D'.start a) (D'.start b))
    (a b : Occurrence n' s')
    (ha : onExterior D' (D'.start a))
    (hb : ¬ onExterior D' (D'.start b)) :
    2 ≤ bCount D' V' := by
  classical
  obtain ⟨d,hd,hf⟩ := walk_cut D' (onExterior D') (hreach a b) ha hb
  obtain ⟨e,heo,hes,hef⟩ := face_cut_return D' (onExterior D') d hd hf
  let f := D'.twin e
  have hfs : onExterior D' (D'.start f) := by
    change onExterior D' (D'.start (D'.twin e))
    rwa [twin_start]
  have hff : ¬ onExterior D' (D'.finish f) := by
    change ¬ onExterior D' (D'.finish (D'.twin e))
    rwa [twin_finish]
  have hdp := cut_port D' d hf
  have hfp := cut_port D' f hff
  have hne : d ≠ f := by
    intro h
    exact D'.twin_other e ((congrArg Sigma.fst h).symm.trans heo.symm)
  have h (x : Occurrence n' s') :
      (if x = d then (1 : ℕ) else 0) + (if x = f then 1 else 0) ≤
        (if onExterior D' (D'.start x) ∧ x.1 ≠ none ∧
          (D'.twin x).1 ≠ none then 1 else 0) := by
    by_cases hx : x = d
    · subst x
      simp [hd,hdp.1,hdp.2,hne]
    · by_cases hy : x = f
      · subst x
        simp [hfs,hfp.1,hfp.2,Ne.symm hne]
      · simp [hx,hy]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq' d (fun _ => (1 : ℕ)),
    Fintype.sum_ite_eq' f (fun _ => (1 : ℕ)),← bCount_darts D' V' hends] at hh
  exact hh

theorem kernel_ports_ge_two (V' : Finset Plane)
    (hends : ∀ d, D'.start d ∈ V')
    (hrange : Set.range D'.start = (V' : Set Plane))
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D'.start d = p ∧ D'.finish d = q)
      (D'.start a) (D'.start b))
    (a : Occurrence n' s') (ha : a.1 = none)
    (hcount : bCount D' V' + qCount D' V' = 4) :
    2 ≤ bCount D' V' := by
  classical
  by_contra hlow
  have hinner : ∃ p : ↥V', ¬ onExterior D' p.val := by
    by_contra hn
    have hall (p : ↥V') : onExterior D' p.val := by
      by_contra hh
      exact hn ⟨p,hh⟩
    have hq : qCount D' V' = 0 := by simp [qCount,hall]
    omega
  obtain ⟨p,hp⟩ := hinner
  have hm : p.val ∈ Set.range D'.start := by rw [hrange]; exact p.property
  obtain ⟨b,hb⟩ := hm
  have h := two_ports D' V' hends hreach a b ⟨a,rfl,ha⟩ (by rw [hb]; exact hp)
  exact hlow h

end Exterior
end
end PolygonDissection.CellKernelPorts
