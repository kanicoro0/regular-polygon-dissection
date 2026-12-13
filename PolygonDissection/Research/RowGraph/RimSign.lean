import PolygonDissection.Research.RowGraph.TreeCaps
import PolygonDissection.Research.RowGraph.OrbitSign

/-! # Read the sign on one rim without joining up the other -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent LeafPairTransport

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
local notation "R" => Side D.s
local notation "P₂" => D.rightPort
local notation "path" => Cut.cls (Wiring.cut (D.wiring p))
def rightStep : Equiv.Perm (Side D.s) := (faceStep D.s none)⁻¹
local notation "σ" => D.rightStep
open Equiv Equiv.Perm

variable (g : Perm (Side D.s)) (x : Side D.s)
    (tr : ∀ C, 0 < D.sCount C → D.disk C)
    (arrows : ∀ s, s ≠ x →
      (D.wiring p).cut.cls (D.rightPort s false) = (D.wiring p).cut.cls (D.rightPort (g s) true))

local notation "τ" => D.rightStep * g

theorem right_next (s : R) : D.end₂ (σ s) false = D.end₂ s true := by
  rw [← D.end₂_step]
  exact congrArg (fun t : R => D.end₂ t true) ((faceStep D.s none).apply_symm_apply s)

include tr arrows in
/-- Complete one unspecified arrow by bijectivity. The orbits are
exactly the corner components, even if the missing connection goes
through the other shore. No ordering of the components is assumed. -/
theorem return_orbits (s t : R) :
    D.rightColour s = D.rightColour t ↔ (τ).SameCycle s t := by
  have step (r : R) : D.end₂ ((τ) r) false = D.end₂ (g r) true := D.right_next _
  have showColour (u v : R) (avoid : ¬ (τ).SameCycle u x)
      (same : D.rightColour u = D.rightColour v) : (τ).SameCycle u v := by
    let col (c : F) := ∃ r, (τ).SameCycle u r ∧ path (P₂ r false) = c
    let test (z) := ∃ r, (τ).SameCycle u r ∧ z = D.end₂ r false
    have ok (d) (h : (N).join d = d) : col (path d) ↔ test (D.site d) := by
      have k (r) (m : (τ).SameCycle u r) :
          path (P₂ r false) = path d ↔
            D.site d = if d.2 then D.end₂ ((τ) r) false else D.end₂ r false := by
        rw [step]
        exact D.cap_test p (D.port_fixed p r false) (D.port_fixed p (g r) true) rfl rfl
          (arrows r (fun e => avoid (e ▸ m))) d h
      constructor
      · rintro ⟨r,m,e⟩
        have a := (k r m).mp e
        cases w : d.2 <;> rw [w] at a
        · exact ⟨_,m,a⟩
        exact ⟨_,m.apply_right,a⟩
      rintro ⟨r,m,e⟩
      cases w : d.2
      · exact ⟨_,m,(k r m).mpr (by rwa [w])⟩
      exact ⟨_,m.inv_apply_right,(k _ m.inv_apply_right).mpr (by rw [w,apply_inv_self];exact e)⟩
    have disk : D.disk (D.rightColour u) := tr _ (card_pos.mpr ⟨_,mem_inter.mpr
        ⟨(D.cluster_iff _ _).mp rfl,D.end₂_mem u false⟩⟩)
    obtain ⟨w,m,e⟩ := (D.cap_constant p (.inr (D.end₂_mem u false)) (.inr (D.end₂_mem v false))
      disk rfl same.symm col test ok).mp ⟨_,.rfl,rfl⟩
    rwa [D.end₂_inj e]
  constructor
  · intro same
    by_cases h : (τ).SameCycle s x
    · by_cases r : (τ).SameCycle t x
      · exact h.trans r.symm
      exact (showColour _ _ r same.symm).symm
    exact showColour _ _ h same
  have equal : ∀ r, D.rightColour ((τ) r) = D.rightColour r := by
    apply complete_colour _ _ x
    intro r ne
    rw [rightColour,step]
    exact congrArg (D.tag p) (arrows r ne).symm
  intro h
  obtain ⟨k,e⟩ := h.exists_nat_pow_eq
  clear h
  subst t
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Perm.mul_apply,equal];exact ih

include tr arrows in
theorem rim_sign :
    Perm.sign g = (-1 : ℤˣ) ^ ((univ.image D.rightColour).card + 1) :=
  return_sign (σ) g D.rightColour x (isCycleOn_inv.mpr (face_cycle D.s none))
    (D.return_orbits p g x tr arrows)

end
end PolygonDissection.Research.RowGraph.Diagram
