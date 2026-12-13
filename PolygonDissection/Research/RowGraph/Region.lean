import PolygonDissection.Research.RowGraph.Weights

/-! # Vertex-side accounting after absorbing the rows without exterior arcs

A region may have several boundary circuits. The parity input concerns
the remaining marks, after absorbing whole even-mark components. -/
namespace PolygonDissection.Research.RowGraph
open Finset ReducedIncidence
open scoped Classical BigOperators
noncomputable section


structure Traffic where
  x : ℕ
  y : ℕ
  c : ℕ
  o : ℕ

def Traffic.cost (t : Traffic) : ℤ := t.x + (t.y : ℤ) + 2 * t.c - t.o

structure Region extends Traffic where
  r : ℕ
  s : ℕ
  χ : ℤ
  e : ℕ

namespace Region
variable (D : Region) {m n : ℕ} {a b : ℝ}

/-- The angle congruence, elementary incidence constraints and topology
used on the vertex side. A disk visits both kinds in one boundary if it
has both kinds of corners. Every region has a boundary. -/
structure Valid (m n : ℕ) : Prop where
  angle : ∃ z : ℤ, 2 * (D.r / (m : ℝ)) - 2 * (D.s / (n : ℝ)) = z ∧
    ((D.r : ℤ) - D.s - z - D.e) % 2 = 0
  marks : D.x = 0 → D.e % 2 = (D.y + D.o) % 2
  odd : D.o ≤ D.c
  euler : D.χ ≤ 1
  disk : D.χ = 1 → 0 < D.r + D.s
  both : D.χ = 1 → 0 < D.r → 0 < D.s → 0 < D.x
  cross : 0 < D.x → 0 < D.r ∧ 0 < D.s
  boundary : D.r = 0 → D.s = 0 → 0 < D.c

def weight (m n : ℕ) (a b : ℝ) :=
  a * (D.r / (m : ℝ)) + b * (D.s / (n : ℝ))

def defect (m n : ℕ) (a b : ℝ) :=
  D.weight m n a b - 2 * D.χ + D.cost

def base : ℝ := if D.χ = 1 then 0 else 1

/-- Every nondisk pays one unit. Saturation there needs the mixed
budget to be maximal. Strictly enlarged pure weights exclude all odd
returns and closed circuits at saturation. -/
theorem local_bound (ok : D.Valid m n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : D.r ≤ m) (hs : D.s ≤ n)
    (ha : (A m : ℝ) ≤ a) (hb : (A n : ℝ) ≤ b) (sum : a+b = W m n) :
    D.base ≤ D.defect m n a b ∧
    (D.base = D.defect m n a b →
      (D.χ ≠ 1 → W m n = m.gcd n) ∧
      ((A m : ℝ) < a → (A n : ℝ) < b → D.y = 0 ∧ D.c = 0)) := by
  obtain ⟨z,angle,par⟩ := ok.angle
  have odd := ok.odd
  have chi := ok.euler
  have zero : 0 ≤ D.cost := by unfold Traffic.cost; omega
  have mixed : 0 < D.r → 0 < D.s → 1 ≤ D.weight m n a b ∧
      (m.gcd n < W m n → 1 < D.weight m n a b) :=
    fun rp sp => mixed_cost hm hn rp sp angle ha hb sum
  by_cases mix : 0 < D.r ∧ 0 < D.s
  · obtain ⟨lo,gt⟩ := mixed mix.1 mix.2
    by_cases disc : D.χ = 1
    · have x := ok.both disc mix.1 mix.2
      have one : 1 ≤ D.cost := by unfold Traffic.cost; omega
      have one' : 1 ≤ (D.cost : ℝ) := by exact_mod_cast one
      simp only [base,disc,if_true,defect,Int.cast_one,ne_eq,not_true_eq_false,
        false_implies,true_and]
      refine ⟨by linarith,fun eq _ _ => ?_⟩
      have exactOne : D.cost = 1 := by exact_mod_cast (show (D.cost : ℝ) = 1 by linarith)
      unfold Traffic.cost at exactOne
      omega
    · have chi' : (D.χ : ℝ) ≤ 0 := by exact_mod_cast (show D.χ ≤ 0 by omega)
      have zero' : 0 ≤ (D.cost : ℝ) := by exact_mod_cast zero
      rw [base,if_neg disc,defect]
      refine ⟨by linarith,fun eq => ⟨fun _ => ?_,fun _ _ => ?_⟩⟩
      · have le : m.gcd n ≤ W m n := le_max_right _ _
        exact le_antisymm (le_of_not_gt (fun lt => by linarith [gt lt])) le
      · have cost0 : D.cost = 0 := by exact_mod_cast (show (D.cost : ℝ) = 0 by linarith)
        unfold Traffic.cost at cost0
        omega
  have hx : D.x = 0 := Nat.eq_zero_of_not_pos (fun h => mix (ok.cross h))
  have e := ok.marks hx
  have floor : ((D.y + D.o : ℕ) : ℝ) ≤ D.cost := by
    exact_mod_cast (show ((D.y + D.o : ℕ) : ℤ) ≤ D.cost by unfold Traffic.cost; omega)
  have pure : 2 ≤ D.weight m n a b + D.cost ∧
      (D.χ = 1 → (A m : ℝ) < a → (A n : ℝ) < b → 2 < D.weight m n a b + D.cost) := by
    by_cases rp : 0 < D.r
    · have se : D.s = 0 := by omega
      simp only [se,Nat.cast_zero,zero_div,mul_zero,sub_zero] at angle
      obtain ⟨lo,gt⟩ := pure_cost hm rp hr angle (t := D.y + D.o) (by omega) ha
      simp only [weight,se,Nat.cast_zero,zero_div,mul_zero,add_zero]
      exact ⟨by linarith,fun _ hi _ => by linarith [gt hi]⟩
    have re : D.r = 0 := by omega
    by_cases sp : 0 < D.s
    · have eq : 2 * (D.s / (n : ℝ)) = ((-z : ℤ) : ℝ) := by
        simp only [re,Nat.cast_zero,zero_div,mul_zero] at angle
        rw [Int.cast_neg]; linarith
      obtain ⟨lo,gt⟩ := pure_cost hn sp hs eq (t := D.y + D.o) (by omega) hb
      simp only [weight,re,Nat.cast_zero,zero_div,mul_zero,zero_add]
      exact ⟨by linarith,fun _ _ hi => by linarith [gt hi]⟩
    have se : D.s = 0 := by omega
    have c := ok.boundary re se
    have z0 : z = 0 := by simpa [re,se,eq_comm] using angle
    have two : 2 ≤ D.cost := by unfold Traffic.cost; omega
    simp only [weight,re,se,Nat.cast_zero,zero_div,mul_zero,zero_add]
    exact ⟨by exact_mod_cast two,fun hd => False.elim (by have := ok.disk hd; omega)⟩
  unfold defect base
  by_cases disc : D.χ = 1
  · rw [if_pos disc,disc,Int.cast_one]
    exact ⟨by linarith [pure.1],fun eq => ⟨fun h => (h rfl).elim,
      fun a' b' => by linarith [pure.2 disc a' b']⟩⟩
  rw [if_neg disc]
  have nonpos : (D.χ : ℝ) ≤ 0 := by exact_mod_cast (show D.χ ≤ 0 by omega)
  exact ⟨by linarith [pure.1],fun _ => by exfalso; linarith [pure.1]⟩

end Region
end
end PolygonDissection.Research.RowGraph
