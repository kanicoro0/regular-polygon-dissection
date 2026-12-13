import PolygonDissection.CellKernelMarking

/-! Count and number actual retained internal darts. No finite-table
membership or geometric realizability is assumed. Unbuilt draft. -/
open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelNumbering
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelPorts CellKernelMarking CellKernelIntervals
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
variable (D : Data n v s Q)
local instance : Fintype (Occurrence n s) := Fintype.ofFinite _

abbrev InternalPort (corners : Finset Plane) :=
  {d : Occurrence n s // keep D corners (D.start d) ∧ d.1 ≠ none ∧ (D.twin d).1 ≠ none}

local instance (corners : Finset Plane) : Fintype (InternalPort D corners) :=
  Fintype.ofFinite _

theorem internal_at_interior (d : Occurrence n s)
    (h : ¬ onExterior D (D.start d)) :
    d.1 ≠ none ∧ (D.twin d).1 ≠ none := by
  constructor
  · intro he
    exact h ⟨d,rfl,he⟩
  · intro he
    exact h ⟨D.rho d,D.rho_start d,he⟩

theorem ports_eq_degree_of_interior (p : Plane)
    (hp : ¬ onExterior D p) : ports D p = degree D p := by
  classical
  unfold ports degree
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : D.start d = p
  · have hi := internal_at_interior D d (by rwa [h])
    simp [h,hi.1,hi.2]
  · simp [h]

theorem port_card (corners V : Finset Plane)
    (hends : ∀ d, D.start d ∈ V) :
    Fintype.card (InternalPort D corners) =
      ∑ p : ↥V, if keep D corners p.val then ports D p.val else 0 := by
  classical
  let T : Finset (Occurrence n s) := Finset.univ.filter
    (fun d => keep D corners (D.start d) ∧ d.1 ≠ none ∧ (D.twin d).1 ≠ none)
  let e : ↥T ≃ InternalPort D corners :=
    { toFun := fun d => ⟨d.val,(Finset.mem_filter.mp d.property).2⟩
      invFun := fun d => ⟨d.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hT : T.card = ∑ d : Occurrence n s,
      if keep D corners (D.start d) ∧ d.1 ≠ none ∧ (D.twin d).1 ≠ none then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp [T]
  rw [← Fintype.card_congr e,Fintype.card_coe,hT]
  symm
  unfold ports
  have hmove (p : ↥V) :
      (if keep D corners p.val then
        (∑ d : Occurrence n s, if D.start d = p.val ∧ d.1 ≠ none ∧
          (D.twin d).1 ≠ none then (1 : ℕ) else 0) else 0) =
      ∑ d : Occurrence n s, if keep D corners p.val ∧ D.start d = p.val ∧
        d.1 ≠ none ∧ (D.twin d).1 ≠ none then 1 else 0 := by
    by_cases h : keep D corners p.val <;> simp [h]
  simp_rw [hmove]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  let p₀ : ↥V := ⟨D.start d,hends d⟩
  rw [Finset.sum_eq_single p₀]
  · simp [p₀]
  · intro b _ hb
    have hne : D.start d ≠ b.val := fun h => hb (Subtype.ext h.symm)
    simp [hne]
  · simp

/-- Exactly b+3q ports remain: exterior ports are all retained, and
each retained interior vertex has degree three. Flat target witnesses
do not contribute a port. -/
theorem port_card_eq (corners V : Finset Plane)
    (hends : ∀ d, D.start d ∈ V)
    (hrange : Set.range D.start = (V : Set Plane))
    (hc : ∀ p ∈ corners, onExterior D p)
    (hthree : Fintype.card A = 3) :
    Fintype.card (InternalPort D corners) = bCount D V + 3*qCount D V := by
  classical
  rw [port_card D corners V hends]
  have h (p : ↥V) :
      (if keep D corners p.val then ports D p.val else 0) =
        (if onExterior D p.val then ports D p.val else 0) +
        3 * (if ¬ onExterior D p.val ∧ degree D p.val = 3 then 1 else 0) := by
    by_cases ho : onExterior D p.val
    · by_cases hk : keep D corners p.val
      · simp [ho,hk]
      · obtain ⟨d,hd,he⟩ := ho
        have hlo := degree_ge_two D p.val d hd
        have hhi : ¬ 3 ≤ degree D p.val := fun hh => hk (Or.inr hh)
        have hdeg : degree D p.val = 2 := by omega
        have hzero : ports D p.val = 0 := by rw [exterior_ports D p.val d hd he,hdeg]
        have ho' : onExterior D p.val := ⟨d,hd,he⟩
        simp [hk,ho',hzero]
    · have hnc : p.val ∉ corners := fun hp => ho (hc _ hp)
      have hdeg := degree_interior_le D p.val ho
      rw [hthree] at hdeg
      rw [ports_eq_degree_of_interior D p.val ho]
      by_cases he : degree D p.val = 3
      · simp [keep,hnc,ho,he]
      · have hn : ¬ 3 ≤ degree D p.val := by omega
        simp [keep,hnc,ho,he,hn]
  unfold bCount qCount
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => h p)

theorem port_card_kernel (corners V : Finset Plane)
    (hends : ∀ d, D.start d ∈ V)
    (hrange : Set.range D.start = (V : Set Plane))
    (hc : ∀ p ∈ corners, onExterior D p)
    (hthree : Fintype.card A = 3)
    (hcount : bCount D V + qCount D V = 4) :
    Fintype.card (InternalPort D corners) = 4+2*qCount D V := by
  rw [port_card_eq D corners V hends hrange hc hthree]
  omega

/-- This numbering is of the actual internal ports, not of a separately
generated abstract graph. Its order can later be permuted to the
boundary-word convention without changing the count. -/
def portNumbering (corners V : Finset Plane)
    (hends : ∀ d, D.start d ∈ V)
    (hrange : Set.range D.start = (V : Set Plane))
    (hc : ∀ p ∈ corners, onExterior D p)
    (hthree : Fintype.card A = 3)
    (hcount : bCount D V + qCount D V = 4) :
    InternalPort D corners ≃ Fin (4+2*qCount D V) :=
  Fintype.equivFinOfCardEq (port_card_kernel D corners V hends hrange hc hthree hcount)

end
end PolygonDissection.CellKernelNumbering
