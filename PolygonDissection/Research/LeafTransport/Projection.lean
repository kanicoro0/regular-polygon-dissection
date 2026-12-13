import PolygonDissection.Research.LeafTransport.CornerTree
import PolygonDissection.Research.LeafTransport.Itinerary

/-! # Reading the chronological flag transport as a corner walk -/
namespace PolygonDissection.Research.LeafTransport.CornerTree
open SimpleGraph AlternatingLeaf LeafPairTransport

section
variable {V E : Type*} {u v : E → V} (x : ℕ → V) (e : ℕ → E)
    (depart : ∀ i, (subdivision u v).Adj (.inl (x i)) (.inr (e i)))
    (arrive : ∀ i, (subdivision u v).Adj (.inr (e i)) (.inl (x (i+1))))

/-- Project `n` successive crossing occurrences, starting at index `i`. -/
def route (i : ℕ) : (n : ℕ) → (subdivision u v).Walk (.inl (x i)) (.inl (x (i+n)))
  | 0 => .nil
  | n+1 => (Walk.cons (depart i) (.cons (arrive i) (route (i+1) n))).copy rfl
      (by rw [Nat.add_right_comm i 1 n, Nat.add_assoc])

private theorem route_length (i n : ℕ) : (route x e depart arrive i n).length = 2*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [route, Walk.length_cons, ih]; omega

/-- Looking inside a projected route recovers the actual edge occurrence. -/
theorem route_edge (i n j : ℕ) (hj : j < n) :
    (route x e depart arrive i n).getVert (2*j+1) = .inr (e (i+j)) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [route, Walk.getVert_cons_succ]
    | succ j =>
      simp only [route, Walk.getVert_copy,
        show 2*(j+1)+1 = (2*j+1)+1+1 by omega, Walk.getVert_cons_succ]
      rw [ih _ _ (by omega), show i+1+j = i+(j+1) by omega]

/-- At even positions non-reversal compares corners; at odd positions it compares
edge *identities*. Distinct owners at a join suffice for the latter test. -/
theorem route_nonbacktracking (i n : ℕ)
    (hv : ∀ j, i ≤ j → j < i+n → x j ≠ x (j+1))
    (he : ∀ j, i ≤ j → j+1 < i+n → e j ≠ e (j+1)) :
    Nonbacktracking (route x e depart arrive i n) := by
  induction n generalizing i with
  | zero =>
    intro j hj
    rw [route_length] at hj
    omega
  | succ n ih =>
    intro j hj
    rw [route_length] at hj
    simp only [route, Walk.getVert_copy]
    cases j with
    | zero => simpa using hv i le_rfl (by omega)
    | succ j =>
      cases j with
      | zero =>
        cases n with
        | zero => omega
        | succ n => simpa [route, Walk.getVert_cons_succ] using he i le_rfl (by omega)
      | succ j =>
        apply ih (i+1) (fun j hj hj' => hv j (by omega) (by omega))
          (fun j hj hj' => he j (by omega) (by omega)) j
        rw [route_length]
        omega

end
section
variable {D V E : Type*} (u v : E → V) (vertex : D → V) (edge : D → E) (C I : D → D)
    (ends : ∀ d, (vertex d = u (edge d) ∧ vertex (C d) = v (edge d)) ∨
      (vertex d = v (edge d) ∧ vertex (C d) = u (edge d)))
    (join : ∀ d, vertex (I d) = vertex d)

include ends in
private theorem at_depart (a : D) (i : ℕ) : (subdivision u v).Adj
    (.inl (vertex (alt C I a (2*i)))) (.inr (edge (alt C I a (2*i)))) :=
  (ends _).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

include ends join in
private theorem at_arrive (a : D) (i : ℕ) : (subdivision u v).Adj
    (.inr (edge (alt C I a (2*i)))) (.inl (vertex (alt C I a (2*(i+1))))) := by
  rw [join_step, join, cross_step]
  exact (ends _).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)

/-- The edges are read from the actual even-index departure flags. -/
def flagRoute (a : D) (n : ℕ) :=
  route (fun i => vertex (alt C I a (2*i))) (fun i => edge (alt C I a (2*i)))
    (at_depart u v vertex edge C I ends a) (at_arrive u v vertex edge C I ends join a) 0 n

theorem firstHit_nonbacktracking [Finite D] (hC : Function.Involutive C)
    (hI : Function.Involutive I) (across : ∀ e, u e ≠ v e)
    (sameEdge : ∀ d, edge (C d) = edge d)
    (changeEdge : ∀ d, I d ≠ d → edge (I d) ≠ edge d)
    (a : Leaf I) (k : ℕ) (hk : hit C I hC hI a.val a.property = 2*k+1) :
    Nonbacktracking (flagRoute u v vertex edge C I ends join a.val (k+1)) := by
  apply route_nonbacktracking
  · intro j _ _
    rw [join_step, join, cross_step]
    rcases ends (alt C I a.val (2*j)) with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2]; apply across
    · rw [h1,h2]; exact (across _).symm
  · intro j _ hj
    have hn := hit_min C I hC hI a.val a.property
      (k := 2*j+1) (by omega) (by omega)
    have he := changeEdge _ hn
    rw [join_step]
    apply Ne.symm
    simpa only [cross_step, sameEdge] using he

end
end PolygonDissection.Research.LeafTransport.CornerTree
