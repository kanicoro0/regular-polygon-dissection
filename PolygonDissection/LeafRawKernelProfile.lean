import PolygonDissection.LeafRawVertexProfile

/-! The same-witness Euler budget fixes the old points for the local
one-interior-branch argument once three exterior ports are located. -/
namespace PolygonDissection.LeafRawPlacement.Raw

open Set ProblemStatement GeometricSubdivision CellOwnerWitness CellFaceOrder
open DirectedCells CellKernelCount CellKernelMarking
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

def exteriorBranches : Finset ↥w.vertices := by
  classical
  exact Finset.univ.filter fun p => onExterior w.data p.val ∧ 0 < ports w.data p.val

def interiorBranches : Finset ↥w.vertices := by
  classical
  exact Finset.univ.filter fun p => ¬ onExterior w.data p.val ∧ degree w.data p.val = 3

theorem mem_exteriorBranches (p : ↥w.vertices) :
    p ∈ w.exteriorBranches ↔ onExterior w.data p.val ∧ 0 < ports w.data p.val := by
  classical
  simp [exteriorBranches]

theorem mem_interiorBranches (p : ↥w.vertices) :
    p ∈ w.interiorBranches ↔ ¬ onExterior w.data p.val ∧ degree w.data p.val = 3 := by
  classical
  simp [interiorBranches]

theorem interiorBranches_card : w.interiorBranches.card = qCount w.data w.vertices := by
  classical
  unfold interiorBranches qCount
  rw [Finset.card_filter]

theorem sum_exteriorBranches :
    ∑ p ∈ w.exteriorBranches, ports w.data p.val = bCount w.data w.vertices := by
  classical
  rw [exteriorBranches, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases ho : onExterior w.data p.val
  · by_cases hp : 0 < ports w.data p.val
    · simp [ho, hp]
    · have hz := Nat.eq_zero_of_not_pos hp
      simp [ho, hz]
  · simp [ho]

theorem one_interior_three_exterior (hthree : Fintype.card A = 3)
    (hq : qCount w.data w.vertices = 1) (hlo : 3 ≤ w.exteriorBranches.card) :
    w.exteriorBranches.card = 3 ∧ w.interiorBranches.card = 1 ∧
      ∀ p ∈ w.exteriorBranches, ports w.data p.val = 1 := by
  classical
  have hcount := w.kernel_count hthree
  have hs : ∑ p ∈ w.exteriorBranches, ports w.data p.val = 3 := by
    rw [w.sum_exteriorBranches]
    omega
  have hbound (p : ↥w.vertices) (hp : p ∈ w.exteriorBranches) : 1 ≤ ports w.data p.val :=
    (w.mem_exteriorBranches p).mp hp |>.2
  have hle := Finset.sum_le_sum (s := w.exteriorBranches) hbound
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
  rw [hs] at hle
  have hcard : w.exteriorBranches.card = 3 := le_antisymm hle hlo
  refine ⟨hcard, w.interiorBranches_card.trans hq, ?_⟩
  intro p hp
  have hl := hbound p hp
  have hn := Finset.sum_le_sum (s := w.exteriorBranches.erase p)
    (fun x hx => hbound x (Finset.mem_of_mem_erase hx))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hp, hcard] at hn
  have he := Finset.sum_erase_add (f := fun x : ↥w.vertices => ports w.data x.val) w.exteriorBranches hp
  rw [hs] at he
  dsimp only at he
  omega

/-- The three classes of old vertices are disjoint when corners
are exterior and have degree two. This lists all old positions. -/
theorem old_iff_classes (corners : Finset Plane) (hthree : Fintype.card A = 3)
    (hc : ∀ p ∈ corners, onExterior w.data p ∧ degree w.data p = 2)
    (p : ↥w.vertices) :
    keep w.data corners p.val ↔ p.val ∈ corners ∨
      p ∈ w.exteriorBranches ∨ p ∈ w.interiorBranches := by
  rw [mem_exteriorBranches, mem_interiorBranches]
  unfold keep
  by_cases ho : onExterior w.data p.val
  · obtain ⟨d,hd,he⟩ := ho
    have ho' : onExterior w.data p.val := ⟨d,hd,he⟩
    have hp := exterior_ports w.data p.val d hd he
    have hh : (3 ≤ degree w.data p.val) ↔ 0 < ports w.data p.val := by omega
    simp only [ho', true_and, not_true_eq_false, false_and, or_false, hh]
  · have hh := degree_interior_le w.data p.val ho
    rw [hthree] at hh
    have hm : p.val ∉ corners := fun h => ho (hc _ h).1
    simp only [ho, hm, false_or, false_and, not_false_eq_true, true_and]
    omega

end
end PolygonDissection.LeafRawPlacement.Raw

#print axioms PolygonDissection.LeafRawPlacement.Raw.one_interior_three_exterior
#print axioms PolygonDissection.LeafRawPlacement.Raw.old_iff_classes
