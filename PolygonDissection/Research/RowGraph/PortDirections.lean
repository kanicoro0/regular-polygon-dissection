import PolygonDissection.Research.RowGraph.PairInvariant
import PolygonDissection.Research.RowGraph.WireActual
import PolygonDissection.Research.RowGraph.BoundaryTransfer

/-! # Endpoint directions transported by the actual rigid motions -/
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

/-- The linear part, with its actual determinant sign. -/
def linear (g : RigidMotion) (z : ℂ) :=
  axis g * (if orientation g = 1 then z else conj z)

def mirror (g : RigidMotion) := decide (orientation g ≠ 1)

theorem linear_neg (g : RigidMotion) (z : ℂ) : linear g (-z) = -linear g z := by
  unfold linear
  split <;> simp

theorem transported_dir (g : RigidMotion) {x y : Plane} (h : x ≠ y) :
    dir (vector (g.toEquiv x) (g.toEquiv y)) = linear g (dir (vector x y)) := by
  rw [affine,linear]
  by_cases e : orientation g = 1
  · rw [if_pos e,if_pos e,dir_mul (axis_norm _) (vector_ne h)]
  rw [if_neg e,if_neg e,dir_mul (axis_norm _) (by simp [vector_ne h]),dir_conj (vector_ne h)]

def heading (x : D.AllEdges) :=
  dir (vector (LeafActualPairing.p D.T D.S x) (LeafActualPairing.q D.T D.S x))

/-- Unit vector pointing from a specified endpoint into the edge. -/
def away (d : D.Slots) := if d.2 then -D.heading d.1 else D.heading d.1

theorem away_norm (d) : ‖D.away d‖ = 1 := by unfold away;split <;> simp [heading]

theorem matched_bit (x : Piece D.t) :
    congrReverse D.T D.S f D.move x = mirror (f (D.T.owner x)) := by
  have ends := D.match_oriented x
  let g := f (D.T.owner x)
  change decide (g.toEquiv (D.T.p x) = D.S.q (D.matchEdge x)) = _
  dsimp only at ends
  by_cases h : orientation (f (D.T.owner x)) = 1
  · rw [if_pos h,Prod.mk.injEq] at ends
    rw [ends.2]
    simp [g,mirror,h,(D.T.edge x).1]
  rw [if_neg h,Prod.mk.injEq] at ends
  rw [ends.2]
  simp [g,mirror,h]

theorem forward (x : Piece D.t) (b : Bool) :
    D.congruent (.inl x,b) = (.inr (D.matchEdge x),xor b (mirror (f (D.T.owner x)))) := by
  rw [← D.matched_bit];rfl

theorem image_ray (x : Piece D.t) (b : Bool) :
    D.away (D.congruent (.inl x,b)) = linear (f (D.T.owner x)) (D.away (.inl x,b)) := by
  have ends := D.match_oriented x
  dsimp only at ends
  rw [D.forward]
  let g := f (D.T.owner x)
  change (if xor b (mirror g) then -dir (vector (D.S.p _) (D.S.q _)) else dir (vector (D.S.p _) (D.S.q _))) =
    linear g (if b then -dir (vector (D.T.p x) (D.T.q x)) else dir (vector (D.T.p x) (D.T.q x)))
  have n := (D.T.edge x).1
  by_cases h : orientation (f (D.T.owner x)) = 1
  · rw [if_pos h,Prod.mk.injEq] at ends
    cases b <;> simp [g,mirror,h,ends,transported_dir _ n,linear_neg]
  rw [if_neg h,Prod.mk.injEq] at ends
  have e := fun (p q : Plane) => (show vector p q = -vector q p by rw [vector_diff,vector_diff,neg_sub])
  have d : dir (vector (D.T.q x) (D.T.p x)) = -dir (vector (D.T.p x) (D.T.q x)) := by
    rw [e,dir_neg (vector_ne n)]
  cases b <;> simp [g,mirror,h,ends,transported_dir _ n.symm,d,linear_neg]

theorem opposite_heading {x y} (e : Opp D.t D.s x y) : D.heading y = -D.heading x := by
  have n : LeafActualPairing.p D.T D.S x ≠ LeafActualPairing.q D.T D.S x := by
    cases x with
    | inl x => exact (D.T.edge x).1
    | inr x => exact (D.S.edge x).1
  rw [heading,← e.2.1,← e.2.2,vector_diff,← neg_sub,← vector_diff,dir_neg (vector_ne n)]
  rfl

theorem exact_join (d : D.Slots) (ne : D.coincident d ≠ d) :
    placement (D.coincident d).1 = placement d.1 ∧ (D.coincident d).2 = !d.2 ∧
    D.away (D.coincident d) = D.away d := by
  obtain ⟨x,b⟩ := d
  have n : D.cutEdge x ≠ x := mt (exactLift_fixed _ (x,b)).mpr ne
  have e := D.cut_opposite n
  have s : D.coincident (x,b) = (D.cutEdge x,!b) := by
    change lift D.cutEdge (exactReverse D.cutEdge) (x,b) = _
    simp [lift,exactReverse,n]
  rw [s]
  exact ⟨e.1.symm,rfl,by cases b <;> simp [away,D.opposite_heading e]⟩

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

/-- A state on a visible port. The Boolean argument of v on each
shore is the xor of the physical endpoint and the transport state. -/
def readState {Y : Type*} (v : Bool → Bool → ℂ → Y) (d : D.Intervals × Bool) (b : Bool) :=
  let s := (D.encode d).val
  v (placement s.1) (xor s.2 b) (D.away s)

theorem readState_eq {Y : Type*} (v : Bool → Bool → ℂ → Y) (i : D.Intervals) (a b : Bool) :
    D.readState v (i,a) b =
      v (placement (D.base i).val) (xor a b) (if a then -D.heading (D.base i).val
        else D.heading (D.base i).val) := by
  rw [readState,D.encode_val]
  rfl

/-- It is enough to check a forward motion of each owner. Full
overlaps reverse the endpoint and the transport state together.
Inverse motions follow by symmetry on the very same slots. -/
theorem read_move {Y : Type*} (v : Bool → Bool → ℂ → Y)
    {R : Y → Y → Prop} (r : Equivalence R)
    (h : ∀ i a z, R (v false a z)
      (v true (!(xor a (mirror (f i)))) (linear (f i) z))) (d b) :
    R (D.readState v d b) (D.readState v ((N).move d) (!b)) := by
  let w (s : D.Slots) (t : Bool) := v (placement s.1) (xor s.2 t) (D.away s)
  have left (x : Piece D.t) (a t : Bool) :
      R (w (.inl x,a) t) (w (D.congruent (.inl x,a)) (!t)) := by
    dsimp only [w]
    rw [D.image_ray,D.forward]
    have eq (e : Bool) : xor (xor a e) (!t) = !(xor (xor a t) e) := by
      cases a <;> cases t <;> cases e <;> rfl
    simp only [placement,eq]
    exact h _ _ _
  have cross (s t) : R (w s t) (w (D.congruent s) (!t)) := by
    rcases s with ⟨x|y,a⟩
    · exact left _ _ _
    have e := left (D.matchEdge.symm y) (D.congruent (.inr y,a)).2 (!t)
    change R (w (D.congruent (.inr y,a)) _) (w (D.congruent (D.congruent (.inr y,a))) _) at e
    rw [D.congruent_inv _,Bool.not_not] at e
    exact r.symm e
  have twin (s t) (ne : D.coincident s ≠ s) : R (w s t) (w (D.coincident s) (!t)) := by
    obtain ⟨e₁,e₂,e₃⟩ := D.exact_join s ne
    dsimp only [w]
    rw [e₁,e₂,e₃,show xor (!s.2) (!t) = xor s.2 t by cases s.2 <;> cases t <;> rfl]
    exact r.refl _
  change R (w (D.encode d).val b) (w (D.encode ((N).move d)).val (!b))
  rw [D.wire_move]
  exact partner_invariant D.congruent_inv D.coincident_inv D.unique R r.refl (@r.trans)
    w cross twin (D.encode d) b

def bearing (i : D.Intervals) := D.heading (D.base i).val

theorem base_kind (i : D.Intervals) : placement (D.base i).val = (N).kind i := by
  rw [D.wire_track];cases i <;> rfl

theorem read_port {Y : Type*} (v : Bool → Bool → ℂ → Y) (i : D.Intervals) (a b : Bool) :
    D.readState v (i,a) b =
      v ((N).kind i) (xor a b) (if a then -D.bearing i else D.bearing i) := by
  rw [D.readState_eq,D.base_kind p]
  rfl

/-- An order-preserving match on the same shore requires both
orientation signs. No condition on the slopes is needed. -/
theorem two_signs {i j} {a : Bool} (s : (N).kind i = (N).kind j)
    (same : (N).move (i,a) = (j,a)) (b : Bool) : ∃ k, mirror (f k) = b := by
  by_contra! miss
  let v (k t : Bool) (_ : ℂ) := if k then t else !(xor t (!b))
  have m := D.read_move p v (R := Eq) (Equivalence.mk (fun _ => rfl) Eq.symm Eq.trans) (by
    intro k t z
    have e : mirror (f k) = !b := by
      have h := miss k
      cases b <;> cases w : mirror (f k) <;> simp_all
    simp [v,e]) (i,a) false
  rw [same,D.read_port p,D.read_port p,s] at m
  cases e : (N).kind j <;> cases a <;> cases b <;> simp [v,e] at m

end
end PolygonDissection.Research.RowGraph.Diagram
