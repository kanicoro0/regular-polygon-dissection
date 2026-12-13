import PolygonDissection.Research.RowGraph.Bearing

/-! # A common state invariant for a single match and a complete return -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- Either one matching, or the entire alternating path between
distinct ends. The first option also applies at an interior seam. -/
def Passage (d e : I × Bool) :=
  W.move d = e ∨ (W.join d = d ∧ W.join e = e ∧ e ≠ d ∧ W.cut.cls d = W.cut.cls e)

def Exposed (i : I) := ∃ a, W.join (i,a) = (i,a)

/-- A passage carrying equal endpoint bits between two exposed
intervals on a given shore. The transferred ports themselves need
not be exposed in the case of a direct match. -/
def SameOrder (k : Bool) := ∃ i j t, W.kind i = k ∧ W.kind j = k ∧ W.Exposed i ∧ W.Exposed j ∧
    W.Passage (i,t) (j,t)

theorem read_passage {Y : Type*} (v : I × Bool → Bool → Y)
    (m : ∀ d t, v d t = v (W.move d) (!t))
    (n : ∀ d t, W.join d ≠ d → v d t = v (W.join d) (!t))
    {d e} (h : W.Passage d e) (a : Bool) : v d a = v e (!a) := by
  rcases h with rfl|⟨f,g,ne,s⟩
  · exact m _ _
  let x : Leaf W.join := ⟨d,f⟩
  let y : Leaf W.join := ⟨e,g⟩
  have r := ((W.cut.leaf_class x y).mp s).resolve_left (fun q => ne (congrArg Subtype.val q))
  have k := partner_invariant W.move_inv W.join_inv W.cut.two Eq (fun _ => rfl)
    (@Eq.trans _) v m n x a
  exact k.trans (congrArg (fun z : Leaf W.join => v z.val (!a)) r.symm)

omit [Fintype I] in
theorem reversed {k} (no : ¬W.SameOrder k) {i}
    (hi : W.kind i = k) (hj : W.kind (W.swap i) = k)
    (ei : W.Exposed i) (ej : W.Exposed (W.swap i)) : W.flip i = true := by
  cases e : W.flip i
  · exact (no ⟨i,_,false,hi,hj,ei,ej,.inl (by simp [move,e])⟩).elim
  rfl

end Wiring

end
end PolygonDissection.Research.RowGraph

namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open EndpointGeometry LeafGeometricPairing LeafActualVD LeafSlotPairing
open LeafPairTransport LeafActualCongruence LeafRigidOrientation
open Aligned
open scoped ComplexConjugate

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

/-- A state ignoring the sign of the ray can be read along either
a single pair or a full path. In each case the state changes once. -/
theorem through_passage {Y : Type*} (v : Bool → Bool → ℂ → Y)
    (neg : ∀ k a z, v k a (-z) = v k a z)
    (motion : ∀ i a z, v false a z = v true (!(xor a (mirror (f i)))) (linear (f i) z))
    {i j t} (pass : (N).Passage (i,t) (j,t)) :
    v ((N).kind i) false (D.bearing i) = v ((N).kind j) true (D.bearing j) := by
  have link (d : D.Intervals × Bool) (a) (ne : (N).join d ≠ d) :
      D.readState v d a = D.readState v ((N).join d) (!a) := by
    rw [← (N).port_at d] at ne ⊢
    let s := (N).node d
    cases d.2 <;> rw [Track.join_port] at ne ⊢ <;>
      split at ne <;> first | contradiction | skip
    all_goals
      rw [if_neg ‹_›]
      simp only [Track.port,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,
        D.read_port p,D.shore_next,D.bearing_next,Bool.false_xor,Bool.true_xor,Bool.not_not,neg]
      split <;> simp [neg]
  have e := (N).read_passage (D.readState v)
    (D.read_move p v (R := Eq) (Equivalence.mk (fun _ => rfl) Eq.symm Eq.trans) motion)
    link pass t
  rw [D.read_port p,D.read_port p] at e
  cases t <;> simpa [neg] using e

theorem passage_signs (ord : (N).SameOrder true) (b : Bool) : ∃ k, mirror (f k) = b := by
  obtain ⟨i,j,t,a,c,_,_,pass⟩ := ord
  by_contra! miss
  let v (k t : Bool) (_ : ℂ) := if k then t else !(xor t (!b))
  have m := D.through_passage p v (fun _ _ _ => rfl) (by
    intro k l z
    have e : mirror (f k) = !b := by
      have h := miss k
      cases b <;> cases w : mirror (f k) <;> simp_all
    simp [v,e]) pass
  simp [v,a,c] at m

end
end PolygonDissection.Research.RowGraph.Diagram
