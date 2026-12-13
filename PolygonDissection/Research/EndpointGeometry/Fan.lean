import PolygonDissection.LeafRawPlacement
import PolygonDissection.CellAngleAccounting

/-! # Neighbouring true sectors in the actual rotation at a vertex
In the full arrangement the exterior is a face. Crossing an interface rotates
one step. A flat receiving sector continues along its opposite ray once more. -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafRigidCorners
open CellOwnerWitness DirectedCells CellAngularFiber LeafCornerOccurrences
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s

abbrev RayUnique := ∀ p, Function.Injective (angleKey D p)

theorem rayUnique_of_raw (hc : ∀ i, IsClosed (Q i)) (hr : ∀ i, closure (interior (Q i)) = Q i)
    (hd : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j)))) : RayUnique w :=
  fun p => arg_injective_at_vertex D
    (CellAngleArc.directed_left_all D w.vertices w.size w.distinct w.boundary w.intersections
      w.exactParams hc hr) hd p

abbrev IsCorner (d : O) := trueCorner (Q d.1) (w.data.start d)

theorem same_ray (h : RayUnique w) {d e : O} (hs : w.data.start d = w.data.start e)
    (ha : (ray D d).arg = (ray D e).arg) : d = e :=
  congrArg Subtype.val (h (w.data.start e) (a₁ := ⟨d,hs⟩) (a₂ := ⟨e,rfl⟩) ha)

theorem flat_ray (d : O) :
    ¬ IsCorner w d ↔ ∃ k : ℝ, 0 < k ∧ ray D (w.data.rho.symm d) = (k : ℂ) * (-ray D d) :=
  (LeafAngleSupply.flat_iff D w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem d).trans
    (CellAngleAccounting.turn_pi_iff_opposite _ _ (ray_ne D _) (ray_ne D _))

/-- If the next sector is flat, the second neighbour is a different true
sector. The statement uses ray uniqueness, without a bound on the number of owners. -/
theorem across_flat (h : RayUnique w) (a : Corner D) (hf : ¬IsCorner w (w.data.rho a.val)) :
    IsCorner w (w.data.rho (w.data.rho a.val)) ∧ w.data.rho (w.data.rho a.val) ≠ a.val := by
  let x := a.val
  let y := w.data.rho x
  let z := w.data.rho y
  obtain ⟨k,hk,hy⟩ := (flat_ray w y).mp hf
  change ray D (w.data.rho.symm (w.data.rho x)) = _ at hy
  rw [Equiv.symm_apply_apply] at hy
  have diff : z ≠ x := by
    intro eq
    apply (flat_ray w x).mpr _ a.property
    have prev : w.data.rho.symm x = y := (w.data.rho.symm_apply_eq.mpr eq.symm)
    refine ⟨k⁻¹,inv_pos.mpr hk,?_⟩
    rw [prev,hy,Complex.ofReal_inv]
    have nz : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  refine ⟨?_,diff⟩
  by_contra hz
  obtain ⟨l,hl,he⟩ := (flat_ray w z).mp hz
  change ray D (w.data.rho.symm (w.data.rho y)) = _ at he
  rw [Equiv.symm_apply_apply] at he
  apply diff
  apply same_ray w h ((w.data.rho_start y).trans (w.data.rho_start x))
  have eq : ray D x = ((k*l : ℝ) : ℂ) * ray D z := by
    rw [hy,he,Complex.ofReal_mul]; ring
  rw [eq,Complex.arg_real_mul _ (mul_pos hk hl)]

/-- Clockwise neighbour after omitting straight sectors. -/
def nextSector (h : RayUnique w) (a : Corner D) : Corner D := by
  classical
  exact if t : IsCorner w (w.data.rho a.val) then ⟨_,t⟩
    else ⟨_,(across_flat w h a t).1⟩

theorem next_start (h : RayUnique w) (a : Corner D) :
    w.data.start (nextSector w h a).val = w.data.start a.val := by
  classical
  unfold nextSector
  split <;> simp only [w.data.rho_start]

theorem next_ne (h : RayUnique w) (a : Corner D) : nextSector w h a ≠ a := by
  classical
  unfold nextSector
  split
  · exact fun he => w.data.rho_ne _ (congrArg Subtype.val he)
  · exact fun he => (across_flat w h a ‹_›).2 (congrArg Subtype.val he)

theorem next_injective (h : RayUnique w) : Function.Injective (nextSector w h) := by
  classical
  intro a b he
  have eq := congrArg Subtype.val he
  unfold nextSector at eq
  split at eq <;> split at eq
  · exact Subtype.ext (w.data.rho.injective eq)
  · exact False.elim (‹¬ IsCorner w (w.data.rho b.val)› (w.data.rho.injective eq ▸ a.property))
  · exact False.elim (‹¬ IsCorner w (w.data.rho a.val)› ((w.data.rho.injective eq).symm ▸ b.property))
  · exact Subtype.ext (w.data.rho.injective (w.data.rho.injective eq))

def sectorPerm (h : RayUnique w) : Equiv.Perm (Corner D) :=
  Equiv.ofBijective _ ⟨next_injective w h, Finite.surjective_of_injective (next_injective w h)⟩

theorem next_owner_ne (h : RayUnique w) (a : Corner D) :
    ((sectorPerm w h a).val).1 ≠ a.val.1 := fun e =>
  next_ne w h a (Subtype.ext (LeafRawBridge.raw_owner_start_injective D _ _ e (next_start w h a)))

end
end PolygonDissection.Research.EndpointGeometry
