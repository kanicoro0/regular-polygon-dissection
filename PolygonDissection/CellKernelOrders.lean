import PolygonDissection.CellKernelFaces
import PolygonDissection.CellKernelNumbering
import PolygonDissection.FiniteCycleOrder

/-! Anchored face and rotation numbering on the same raw witness.
Draft pending target build and audit. -/
namespace PolygonDissection.CellKernelOrders
open Set
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelIntervals CellKernelFaces CellKernelMarking
open CellKernelNumbering FiniteCycleOrder
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
variable (D : Data n v s Q) (R : Plane → Prop)
  (hhit : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
  (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)

local instance : Fintype (Occurrence n s) := Fintype.ofFinite _
local instance : DecidableEq (Occurrence n s) := Classical.decEq _
local instance : Fintype (Retained D R) := Fintype.ofFinite _

def facePerm : Equiv.Perm (Retained D R) :=
  Equiv.ofBijective (CellKernelFaces.next D R hhit) (next_bijective D R hhit hdeg)

def faceSet (i : I) : Finset (Retained D R) := by
  classical
  exact Finset.univ.filter (fun a => a.val.1 = i)

theorem mem_faceSet (i : I) (a : Retained D R) :
    a ∈ faceSet D R i ↔ a.val.1 = i := by
  classical
  simp [faceSet]

theorem faceCycle (i : I) :
    (facePerm D R hhit hdeg).IsCycleOn (faceSet D R i : Set (Retained D R)) := by
  apply cycle_of_iterates
  · intro a
    rw [mem_faceSet,mem_faceSet]
    change a.val.1 = i ↔ (CellKernelFaces.next D R hhit a).val.1 = i
    rw [next_owner]
  · intro a ha b hb
    exact (reaches_iff_owner D R hhit hdeg a b).mpr
      (((mem_faceSet D R i a).mp ha).trans ((mem_faceSet D R i b).mp hb).symm)

def faceOrder (i : I) (a : Retained D R) (ha : a.val.1=i) :
    Fin (faceSet D R i).card ≃ ↥(faceSet D R i) :=
  numbering _ _ (faceCycle D R hhit hdeg i) a ((mem_faceSet D R i a).mpr ha)

/-- Opposite to the exterior face direction is exactly the orientation
required for the exterior word. Anchor at the chosen target corner. -/
def reverseFaceOrder (i : I) (a : Retained D R) (ha : a.val.1=i) :
    Fin (faceSet D R i).card ≃ ↥(faceSet D R i) :=
  numbering (facePerm D R hhit hdeg)⁻¹ _ (faceCycle D R hhit hdeg i).inv
    a ((mem_faceSet D R i a).mpr ha)

theorem reverseFaceOrder_step (i : I) (a : Retained D R) (ha : a.val.1=i)
    (j : Fin (faceSet D R i).card) :
    CellKernelFaces.next D R hhit
      (reverseFaceOrder D R hhit hdeg i a ha
        ⟨(j.val+1)%(faceSet D R i).card,Nat.mod_lt _
          (Finset.card_pos.mpr ⟨a,(mem_faceSet D R i a).mpr ha⟩)⟩).val =
      (reverseFaceOrder D R hhit hdeg i a ha j).val := by
  have h := numbering_step (facePerm D R hhit hdeg)⁻¹ _
    (faceCycle D R hhit hdeg i).inv a ((mem_faceSet D R i a).mpr ha) j
  have he := congrArg (facePerm D R hhit hdeg) h
  simpa only [Equiv.Perm.apply_inv_self,reverseFaceOrder,facePerm] using he.symm

/-- Local order can be obtained directly on the raw vertex fiber, since
retention keeps every outgoing dart of any retained vertex. -/
def vertexSet (p : Plane) : Finset (Occurrence n s) := by
  classical
  exact Finset.univ.filter (fun d => D.start d = p)

theorem mem_vertexSet (p : Plane) (d : Occurrence n s) :
    d ∈ vertexSet D p ↔ D.start d = p := by
  classical
  simp [vertexSet]

theorem vertexCycle (p : Plane)
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b) :
    D.rho.IsCycleOn (vertexSet D p : Set (Occurrence n s)) := by
  apply cycle_of_iterates
  · intro a
    rw [mem_vertexSet,mem_vertexSet,D.rho_start]
  · intro a ha b hb
    exact hrot a b (((mem_vertexSet D p a).mp ha).trans ((mem_vertexSet D p b).mp hb).symm)

def vertexOrder (p : Plane) (a : Occurrence n s) (ha : D.start a=p)
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b) :
    Fin (vertexSet D p).card ≃ ↥(vertexSet D p) :=
  numbering _ _ (vertexCycle D p hrot) a ((mem_vertexSet D p a).mpr ha)

section Exterior
variable {A : Type*} [Fintype A]
  {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : Option A → Set Plane}
variable (E : Data n' v' s' Q')

/-- The two boundary darts at a vertex are the unique exterior-owned
dart and its local rotation predecessor. This does not depend on the
choice of raw subdivisions or on a geometric ray sort. -/
theorem boundary_ends (a d : Occurrence n' s') (ha : a.1=none)
    (hs : E.start d = E.start a) :
    (d.1 = none ∨ (E.twin d).1 = none) ↔
      (d = a ∨ d = E.rho.symm a) := by
  constructor
  · rintro (h|h)
    · exact Or.inl (same_start_owner E d a hs (h.trans ha.symm))
    · right
      apply E.rho.injective
      rw [Equiv.apply_symm_apply]
      exact same_start_owner E (E.rho d) a
        ((E.rho_start d).trans hs) (h.trans ha.symm)
  · rintro (rfl|rfl)
    · exact Or.inl ha
    · right
      change (E.rho (E.rho.symm a)).1=none
      rwa [Equiv.apply_symm_apply]

theorem boundary_port_upper (a : Occurrence n' s') (ha : a.1=none)
    (hthree : Fintype.card A=3) :
    ports E (E.start a) ≤ 2 := by
  have hd := E.vertex_degree_le (E.start a)
  rw [← degree_eq_card,Fintype.card_option,hthree] at hd
  rw [exterior_ports E _ a rfl ha]
  omega

theorem side_retained_port_positive (corners : Finset Plane)
    (a : Occurrence n' s') (ha : a.1=none)
    (hk : keep E corners (E.start a)) (hc : E.start a ∉ corners) :
    0 < ports E (E.start a) := by
  have hd : 3 ≤ degree E (E.start a) := hk.resolve_left hc
  rw [exterior_ports E _ a rfl ha]
  omega

/-- The forward outer dart at an exterior-word vertex is the twin of
the next exterior-owned dart (which travels backwards along the word).
Its local rotation successor is the backward dart at this vertex. -/
theorem boundary_rotation_link (R' : Plane → Prop)
    (hh : ∀ i, ∃ b : FaceCell (s' i), R' (E.start ⟨i,b⟩))
    (a b : Retained E R')
    (h : CellKernelFaces.next E R' hh b = a) :
    kernelRho E R' (kernelTwin E R' hh b) = a := h

end Exterior
end
end PolygonDissection.CellKernelOrders
