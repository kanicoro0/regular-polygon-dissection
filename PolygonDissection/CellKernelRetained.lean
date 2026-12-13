import PolygonDissection.CellKernelCount

/-! Independent next-stage draft: degree-two vertices and retained faces.
Not part of the first recovery CI batch. -/
open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelRetained
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph CellKernelCount
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : Fintype (Occurrence n s) := Fintype.ofFinite _
variable (D : Data n v s Q)

/-- At a degree-two vertex, the two distinct outgoing darts are precisely
a and rho a. No ray ordering beyond the checked rotation is needed. -/
theorem degree_two_outgoing (a b : Occurrence n s)
    (hs : D.start b = D.start a) (hd : degree D (D.start a) = 2) :
    b = a ∨ b = D.rho a := by
  classical
  by_contra hn
  have hba : b ≠ a := fun h => hn (Or.inl h)
  have hbr : b ≠ D.rho a := fun h => hn (Or.inr h)
  have hra := D.rho_ne a
  have h (d : Occurrence n s) :
      (if d = a then (1 : ℕ) else 0) +
        (if d = D.rho a then 1 else 0) + (if d = b then 1 else 0) ≤
        (if D.start d = D.start a then 1 else 0) := by
    by_cases h₁ : d = a
    · subst d
      simp [Ne.symm hra,Ne.symm hba]
    · by_cases h₂ : d = D.rho a
      · subst d
        simp [hra,Ne.symm hbr,D.rho_start]
      · by_cases h₃ : d = b
        · subst d
          simp [hba,hbr,hs]
        · simp [h₁,h₂,h₃]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun d _ => h d)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Fintype.sum_ite_eq' a (fun _ => (1 : ℕ)),
    Fintype.sum_ite_eq' (D.rho a) (fun _ => (1 : ℕ)),
    Fintype.sum_ite_eq' b (fun _ => (1 : ℕ))] at hh
  change 1 + 1 + 1 ≤ degree D (D.start a) at hh
  omega

theorem degree_two_rotation (a : Occurrence n s)
    (hd : degree D (D.start a) = 2) :
    D.rho (D.rho a) = a := by
  have hs : D.start (D.rho (D.rho a)) = D.start a := by
    rw [D.rho_start,D.rho_start]
  rcases degree_two_outgoing D a (D.rho (D.rho a)) hs hd with h|h
  · exact h
  · exact (D.rho_ne (D.rho a) h).elim

/-- Reversal of one adjacent pair through a removed vertex.
This is the local rule needed for reversing an entire retained interval. -/
theorem reverse_step (a b : Occurrence n s) (hab : D.phi a = b)
    (hd : degree D (D.start b) = 2) :
    D.phi (D.twin b) = D.twin a := by
  have hr : D.rho (D.twin a) = b := by
    change D.phi (D.twin (D.twin a)) = b
    rw [D.twin_involutive]
    exact hab
  have hs : D.start (D.twin a) = D.start b := by
    rw [← D.rho_start (D.twin a),hr]
  have h := degree_two_rotation D (D.twin a) (by rwa [hs])
  rw [hr] at h
  exact h

def faceVertex (i : I) (p : Plane) : Prop :=
  ∃ a : FaceCell (s i), D.start ⟨i,a⟩ = p

/-- A face whose every vertex has degree two is closed under *all*
outgoing edges, including the other-owned dart at each vertex. -/
theorem degree_two_face_closed (i : I)
    (hdegree : ∀ a : FaceCell (s i), degree D (D.start ⟨i,a⟩) = 2)
    (e : Occurrence n s) (he : faceVertex D i (D.start e)) :
    faceVertex D i (D.finish e) := by
  obtain ⟨a,ha⟩ := he
  let prev : Occurrence n s := ⟨i,(D.face i).symm a⟩
  let b := D.twin prev
  have hp : D.phi prev = (⟨i,a⟩ : Occurrence n s) := by
    change (⟨i,D.face i ((D.face i).symm a)⟩ : Occurrence n s) = ⟨i,a⟩
    rw [Equiv.apply_symm_apply]
  have hr : D.rho b = (⟨i,a⟩ : Occurrence n s) := by
    change D.phi (D.twin (D.twin prev)) = _
    rw [D.twin_involutive]
    exact hp
  have hbs : D.start b = D.start ⟨i,a⟩ := by
    rw [← D.rho_start b,hr]
  have hbr : b = D.rho ⟨i,a⟩ := by
    rcases degree_two_outgoing D ⟨i,a⟩ b hbs (hdegree a) with h|h
    · exact (D.rho_ne b (hr.trans h.symm)).elim
    · exact h
  rcases degree_two_outgoing D ⟨i,a⟩ e ha.symm (hdegree a) with h|h
  · subst e
    exact ⟨D.face i a,D.phi_endpoint ⟨i,a⟩⟩
  · rw [← hbr] at h
    subst e
    exact ⟨(D.face i).symm a,(twin_finish D prev).symm⟩

/-- Every face intersects any nonempty retained vertex set containing
all vertices not of degree two. The same primal reachability proves
this, without a vertex-deleted graph or an auxiliary dual graph. -/
theorem every_face_hits (R : Plane → Prop)
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (r : Occurrence n s) (hr : R (D.start r))
    (i : I) (a : FaceCell (s i)) :
    ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩) := by
  classical
  by_contra hnone
  have hn (b : FaceCell (s i)) : ¬ R (D.start ⟨i,b⟩) :=
    fun h => hnone ⟨b,h⟩
  have hc (e : Occurrence n s) :
      faceVertex D i (D.start e) → faceVertex D i (D.finish e) :=
    degree_two_face_closed D i (fun b => hdeg ⟨i,b⟩ (hn b)) e
  have lift (p q : Plane)
      (h : Relation.ReflTransGen
        (fun x y : Plane => ∃ d, D.start d = x ∧ D.finish d = y) p q)
      (hp : faceVertex D i p) : faceVertex D i q := by
    induction h with
    | refl => exact hp
    | @tail y z _ hstep ih =>
      obtain ⟨e,hs,hf⟩ := hstep
      rw [← hf]
      apply hc e
      rw [hs]
      exact ih
  obtain ⟨b,hb⟩ := lift _ _ (hreach ⟨i,a⟩ r) ⟨a,rfl⟩
  exact hn b (by rwa [hb])

end
end PolygonDissection.CellKernelRetained
