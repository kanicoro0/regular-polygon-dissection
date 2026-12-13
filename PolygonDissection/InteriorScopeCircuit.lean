import PolygonDissection.InteriorScopeCycle

namespace PolygonDissection.InteriorScope
open ProblemStatement

/-- Stop a walk with no immediate reversal at its first repeated vertex. -/
theorem finite_circuit {V : Type*} [Finite V] (G : SimpleGraph V) (start : V)
    (forward : ∀ p skip, ∃ q, G.Adj p q ∧ q ≠ skip) :
    ∃ n, 3 ≤ n ∧ ∃ w : Fin n → V, Function.Injective w ∧ ∀ i, G.Adj (w i) (w (next i)) := by
  classical
  choose succ step fresh using forward
  let state : ℕ → V × V := Nat.rec (start,succ start start)
    (fun _ e => (e.2,succ e.2 e.1))
  let v (n : ℕ) := (state n).1
  have adj (n : ℕ) : G.Adj (v n) (v (n+1)) := by
    cases n with
    | zero => exact step _ _
    | succ n => exact step _ _
  have back (n : ℕ) : v (n+2) ≠ v n := fresh _ _
  have repeatAt : ∃ t : ℕ, ∃ s < t, v s = v t := by
    obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨j,i,h,e⟩
    · exact ⟨i,j,h,e.symm⟩
  let t := Nat.find repeatAt
  obtain ⟨s,hst,eq⟩ := Nat.find_spec repeatAt
  change s < t at hst
  change v s = v t at eq
  have uniq {a b : ℕ} (ha : a < t) (hb : b < t) (e : v a = v b) : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (Nat.find_min repeatAt hb ⟨a,h,e⟩)
    · exact h
    · exact False.elim (Nat.find_min repeatAt ha ⟨b,h,e.symm⟩)
  let n := t-s
  have hn : 3 ≤ n := by
    have h1 : t ≠ s+1 := fun e => (adj s).ne (e ▸ eq)
    have h2 : t ≠ s+2 := fun e => back s (e ▸ eq.symm)
    dsimp [n]; omega
  let w (i : Fin n) := v (s+i.val)
  refine ⟨n,hn,w,?_,?_⟩
  · intro i j e
    have hi := i.isLt; have hj := j.isLt
    dsimp [n] at hi hj
    exact Fin.ext (Nat.add_left_cancel (uniq (by omega) (by omega) e))
  · intro i
    have hi := i.isLt
    by_cases h : i.val+1 < n
    · change G.Adj (v (s+i.val)) (v (s+(i.val+1)%n))
      rw [Nat.mod_eq_of_lt h,← Nat.add_assoc]; exact adj _
    · have e : i.val+1 = n := by omega
      change G.Adj (v (s+i.val)) (v (s+(i.val+1)%n))
      rw [e,Nat.mod_self,Nat.add_zero,eq]
      have last : t = s+i.val+1 := by dsimp [n] at e; omega
      rw [last]; exact adj _

end PolygonDissection.InteriorScope
#print axioms PolygonDissection.InteriorScope.finite_circuit
