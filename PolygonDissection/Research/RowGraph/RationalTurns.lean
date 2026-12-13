import PolygonDissection.Research.RowGraph.Scale
import Mathlib.Data.ZMod.Units

/-! # Simultaneous separation from every rational turn

Use a finite conductor for each element. Equality with a union is
proved by the universal property of a field containing every turn,
without taking a compatible tower of Galois automorphisms.
-/
namespace PolygonDissection.Research.RowGraph
open Aligned
open scoped ComplexConjugate Real Classical
noncomputable section
namespace Conjugates
open UnitSigns
variable {m n s d : ℕ}

theorem allowed_dvd {A : Subfield ℝ} (h : 0 < d) (dv : m ∣ d)
    (ok : 2 / (d:ℝ) ∈ allowed A) : 2 / (m:ℝ) ∈ allowed A := by
  obtain ⟨k,rfl⟩ := dv
  have hk : 0 < k := Nat.pos_of_mul_pos_left h
  have hm : 0 < m := Nat.pos_of_mul_pos_right h
  convert (allowed A).nsmul_mem ok k using 1
  rw [nsmul_eq_mul,Nat.cast_mul]
  field_simp
  ring

def turnField : Subfield ℝ where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∀ A : Subfield ℝ, 2/(d:ℝ) ∈ allowed A → x ∈ A}
  add_mem' := by
    rintro x y ⟨a,p,h⟩ ⟨b,q,k⟩
    have pq := Nat.mul_pos p q
    exact ⟨a*b,pq,fun A t => A.add_mem (h A (allowed_dvd pq (dvd_mul_right a b) t))
      (k A (allowed_dvd pq (dvd_mul_left b a) t))⟩
  mul_mem' := by
    rintro x y ⟨a,p,h⟩ ⟨b,q,k⟩
    have pq := Nat.mul_pos p q
    exact ⟨a*b,pq,fun A t => A.mul_mem (h A (allowed_dvd pq (dvd_mul_right a b) t))
      (k A (allowed_dvd pq (dvd_mul_left b a) t))⟩
  zero_mem' := ⟨1,one_pos,fun A _ => A.zero_mem⟩
  one_mem' := ⟨1,one_pos,fun A _ => A.one_mem⟩
  neg_mem' := by
    rintro x ⟨d,p,h⟩
    exact ⟨d,p,fun A t => A.neg_mem (h A t)⟩
  inv_mem' := by
    rintro x ⟨d,p,h⟩
    exact ⟨d,p,fun A t => A.inv_mem (h A t)⟩

theorem base_turn (h : 0 < d) : 2/(d:ℝ) ∈ allowed turnField :=
  ⟨⟨d,h,fun _ t => t.1⟩,⟨d,h,fun _ t => t.2⟩⟩

theorem rational_turn (r : ℚ) : (r : ℝ) ∈ allowed turnField := by
  have h := base_turn (Nat.mul_pos (by decide : 0 < 2) r.den_pos)
  convert (allowed turnField).zsmul_mem h r.num using 1
  rw [zsmul_eq_mul,Rat.cast_def]
  push_cast
  field_simp
  ring

theorem unit_lift (p : 0 < d) (dv : n ∣ d) (u : s.Coprime n) :
    ∃ l, Nat.Coprime l d ∧ l ≡ s [MOD n] := by
  letI : NeZero d := ⟨p.ne'⟩
  let h := (ZMod.isUnit_iff_coprime _ _).mpr u
  obtain ⟨k,hk⟩ := ZMod.unitsMap_surjective dv h.unit
  rw [ZMod.unitsMap_def,← Units.eq_iff,Units.coe_map,IsUnit.unit_spec,MonoidHom.coe_coe] at hk
  refine ⟨(k.val : ZMod d).val,(ZMod.isUnit_iff_coprime _ _).mp ?_,?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact k.isUnit
  rw [← ZMod.natCast_eq_natCast_iff,← hk,ZMod.natCast_val,ZMod.castHom_apply]

theorem turnField_le (A : Subfield ℝ) (h : ∀ r : ℚ, (r:ℝ) ∈ allowed A) :
    turnField ≤ A := by
  rintro x ⟨d,_,t⟩
  exact t A (by simpa using h (2/d))

/-- A finite-conductor element could be transported along an embedding
with the original opposite signs. No such element squares to the
ratio forced by the two hosts. -/
theorem turn_separation (hm : 3 ≤ m) (hn : 3 ≤ n) (co : s.Coprime (4*(m*n)))
    (diff : ¬(Upper m s ↔ Upper n s)) {r : ℝ}
    (area : m * Aligned.slope (step m) = n * Aligned.slope (step n) * r^2) :
    r ∉ turnField := by
  rintro ⟨d,p,t⟩
  let N := 4*(m*n)*d
  have pos : 0 < N := by unfold N; positivity
  have dv : 4*(m*n) ∣ N := dvd_mul_right _ _
  have dm : m ∣ 4*(m*n) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have dn : n ∣ 4*(m*n) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨k,unit,same⟩ := unit_lift pos dv co
  obtain ⟨E,inst,i,j,z⟩ := pair pos unit
  have a := z.reduce pos (dm.trans dv)
  have b := z.reduce pos (dn.trans dv)
  have g := z.reduce pos ((dvd_mul_right 4 (m*n)).trans dv)
  rw [step_four] at g
  obtain ⟨ε,sign,hi⟩ := g.fourth
  have u := z.reduce pos (show d ∣ N from dvd_mul_left _ _)
  have h := t (realImage i j) (Links.real_turn sign hi u (unit_power _ _))
  obtain ⟨x,c⟩ := mem_real.mp h
  have neq : ¬(Upper m k ↔ Upper n k) := fun h => diff
    ((upper_invariant (same.of_dvd dm)).symm.trans (h.trans (upper_invariant (same.of_dvd dn))))
  exact opposite hm hn (unit.of_dvd_right (dm.trans dv)) (unit.of_dvd_right (dn.trans dv))
    neq x (area_conjugate sign hi a b c area)

theorem outside_of_lt (hm : 3 ≤ m) (lt : m < n) (a : ¬ (m = 3 ∧ n = 6))
    (b : ¬ (m = 4 ∧ n = 12)) {r : ℝ}
    (area : m * Aligned.slope (step m) = n * Aligned.slope (step n) * r^2) :
    r ∉ turnField := by
  obtain ⟨s,co,diff⟩ := ((classification hm lt).resolve_left a).resolve_left b
  exact turn_separation hm (by omega) co diff area

theorem root_three : Real.sqrt 3 ∈ turnField := by
  have r := ((allowed_iff _ _).mp (rational_turn (1/6))).1
  rw [show ((↑((1:ℚ)/6) : ℝ) * π) = π/6 by norm_num;ring,Real.cos_pi_div_six] at r
  simpa using turnField.add_mem r r

theorem root_two : Real.sqrt 2 ∈ turnField := by
  have r := ((allowed_iff _ _).mp (rational_turn (1/4))).1
  rw [show ((↑((1:ℚ)/4) : ℝ) * π) = π/4 by norm_num;ring,Real.cos_pi_div_four] at r
  simpa using turnField.add_mem r r

theorem absorb_root {c r : ℝ} (hc : c ∈ turnField) (sq : (c*r)^2 = 2) :
    r ∈ turnField := by
  have ne : c ≠ 0 := by rintro rfl; norm_num at sq
  have k : c*r ∈ turnField := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (sq.trans (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)).symm) with h|h
    · rw [h]; exact root_two
    rw [h]; exact turnField.neg_mem root_two
  simpa only [mul_div_cancel_left₀ _ ne] using turnField.div_mem k hc

/-- Exact exceptions to separation by the field of rational turns. -/
theorem turnField_iff (hm : 3 ≤ m) (lt : m < n) {r : ℝ}
    (area : m * Aligned.slope (step m) = n * Aligned.slope (step n) * r^2) :
    r ∈ turnField ↔ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 12) := by
  constructor
  · intro h
    by_contra! no
    exact outside_of_lt hm lt (by tauto) (by tauto) area h
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · have two : (2:ℝ) ∈ turnField := by simpa using SubfieldClass.ratCast_mem turnField (2:ℚ)
    exact absorb_root (turnField.mul_mem two root_three) (three_six (by simpa using area))
  have three : (3:ℝ) ∈ turnField := by simpa using SubfieldClass.ratCast_mem turnField (3:ℚ)
  exact absorb_root (turnField.add_mem three root_three) (four_twelve (by simpa using area))

end Conjugates
end
end PolygonDissection.Research.RowGraph
