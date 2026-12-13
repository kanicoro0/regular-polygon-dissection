import PolygonDissection.Research.RowGraph.SingleOwner
import PolygonDissection.Research.RowGraph.Equality

/-! # Small sides at equality

If equality is attainable with the two separate weights, each
exterior has enough room for two changes. This excludes the triangle,
square and hexagon. The pentagon then allows exactly two owners.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement
open scoped Classical
noncomputable section

variable {m n k : ℕ}

theorem W_comm (m n) : W m n = W n m := by rw [W,W,add_comm,Nat.gcd_comm m n]

theorem W_le (hm : 3 ≤ m) (n : ℕ) : W m n ≤ m + 2 := by
  have a : A m ≤ m - 2 := Nat.gcd_le_left _ (by omega)
  have b : A n ≤ 4 := Nat.gcd_le_right _ (by decide)
  have c : m.gcd n ≤ m := Nat.gcd_le_left _ (by omega)
  unfold W
  omega

theorem each_side_le (hm : 3 ≤ m) (hn : 3 ≤ n) (h : m+n+6 ≤ 4*k + W m n) :
    m + 4 ≤ 4*k ∧ n + 4 ≤ 4*k := by
  have l := W_le hm n
  have r := W_le hn m
  rw [W_comm] at r
  omega

theorem needs_three (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    (h : m+n+6 ≤ 4*k + W m n) : 3 ≤ k := by
  obtain ⟨l,r⟩ := each_side_le hm hn h
  by_contra! small
  rcases (show (m = 3 ∧ n = 4) ∨ (m = 4 ∧ n = 3) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num [W,A,Nat.gcd] at h
    omega
  norm_num [W,A,Nat.gcd] at h
  omega

theorem room (hm : 3 ≤ m) (h : 4 + A m ≤ m) : m = 5 ∨ 7 ≤ m := by
  have := A_cases hm
  omega

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
variable {L M : ℝ} (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
include D a b ne

theorem three : 3 ≤ Fintype.card K :=
  needs_three a.size b.size ne (by have := D.bound a b ne; omega)

variable (win : m.gcd n < W m n) (eq : m+n+6 = 4 * Fintype.card K + W m n)
include win eq

theorem room_at_equality : (m = 5 ∨ 7 ≤ m) ∧ (n = 5 ∨ 7 ≤ n) := by
  have two : 1 < Fintype.card K := by have := D.three a b ne; omega
  obtain ⟨_,_,r,s⟩ := D.exterior_contacts a b ne win eq
  have p := D.left.joint_lower two
  have q := D.right.joint_lower two
  exact ⟨room a.size (by omega),room b.size (by omega)⟩

theorem owners_at_equality :
    2 * (Tiling.outerOwners D.t).card + A m ≤ m ∧
    2 * (Tiling.outerOwners D.s).card + A n ≤ n := by
  have two : 1 < Fintype.card K := by have := D.three a b ne; omega
  obtain ⟨_,_,r,s⟩ := D.exterior_contacts a b ne win eq
  have p := D.left.owners_le_contacts D.t two
  have q := D.right.owners_le_contacts D.s two
  omega

end Diagram

end
end PolygonDissection.Research.RowGraph
