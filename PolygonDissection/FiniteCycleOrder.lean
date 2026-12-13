import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.List.FinRange

/-! Number a finite single orbit with a prescribed origin.
Used both for face cycles and for vertex rotations; no search over words.
Draft pending target build and audit. -/
namespace PolygonDissection.FiniteCycleOrder
open Set
noncomputable section

variable {X : Type*} [Finite X] (f : Equiv.Perm X) (S : Finset X)

theorem cycle_of_iterates
    (hmem : ∀ x, x ∈ S ↔ f x ∈ S)
    (hreach : ∀ x ∈ S, ∀ y ∈ S, ∃ m : ℕ, (f : X → X)^[m] x = y) :
    f.IsCycleOn (S : Set X) := by
  refine ⟨⟨?_,f.injective.injOn,?_⟩,?_⟩
  · intro x hx
    exact (hmem x).mp hx
  · intro y hy
    refine ⟨f.symm y,?_,f.apply_symm_apply y⟩
    apply (hmem (f.symm y)).mpr
    simpa only [Equiv.apply_symm_apply] using hy
  · intro x hx y hy
    obtain ⟨m,hm⟩ := hreach x hx y hy
    refine ⟨(m : ℤ),?_⟩
    rw [zpow_natCast]
    simpa only [Equiv.Perm.iterate_eq_pow] using hm

variable (h : f.IsCycleOn (S : Set X)) (a : X) (ha : a ∈ S)

def orbitMap (i : Fin S.card) : ↥S :=
  ⟨(f ^ i.val) a,h.1.mapsTo.perm_pow _ ha⟩

theorem orbitMap_bijective : Function.Bijective (orbitMap f S h a ha) := by
  constructor
  · intro i j hij
    apply Fin.ext
    have he : (f ^ i.val) a = (f ^ j.val) a := congrArg Subtype.val hij
    have hm := (h.pow_apply_eq_pow_apply ha).mp he
    exact hm.eq_of_lt_of_lt i.isLt j.isLt
  · intro x
    obtain ⟨i,hi,he⟩ := h.exists_pow_eq ha x.property
    exact ⟨⟨i,hi⟩,Subtype.ext he⟩

def numbering : Fin S.card ≃ ↥S :=
  Equiv.ofBijective _ (orbitMap_bijective f S h a ha)

theorem numbering_zero :
    (numbering f S h a ha ⟨0,Finset.card_pos.mpr ⟨a,ha⟩⟩).val = a := by
  change (f ^ (0 : ℕ)) a = a
  simp

theorem numbering_step (i : Fin S.card) :
    f (numbering f S h a ha i).val =
      (numbering f S h a ha
        ⟨(i.val+1)%S.card,Nat.mod_lt _ (Finset.card_pos.mpr ⟨a,ha⟩)⟩).val := by
  change f ((f ^ i.val) a) = (f ^ ((i.val+1)%S.card)) a
  have hm : (i.val+1) % S.card ≡ i.val+1 [MOD S.card] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod]
  have he := (h.pow_apply_eq_pow_apply ha).mpr hm
  rw [he,pow_succ',Equiv.Perm.mul_apply]

/-- Use the very same numbering as a nonempty duplicate-free list. -/
def orbitList : List X :=
  (List.finRange S.card).map (fun i => (numbering f S h a ha i).val)

theorem orbitList_length : (orbitList f S h a ha).length = S.card := by
  simp [orbitList]

theorem orbitList_nodup : (orbitList f S h a ha).Nodup := by
  unfold orbitList
  apply List.Nodup.map
  · intro i j hij
    exact (numbering f S h a ha).injective (Subtype.ext hij)
  · exact List.nodup_finRange _

theorem orbitList_mem (x : X) : x ∈ orbitList f S h a ha ↔ x ∈ S := by
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
    exact hi ▸ (numbering f S h a ha i).property
  · intro hx
    obtain ⟨i,hi⟩ := (numbering f S h a ha).surjective ⟨x,hx⟩
    exact List.mem_map.mpr ⟨i,by simp,congrArg Subtype.val hi⟩

end
end PolygonDissection.FiniteCycleOrder
