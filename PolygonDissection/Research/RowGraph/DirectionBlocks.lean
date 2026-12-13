import PolygonDissection.Research.RowGraph.RimBlocks
import PolygonDissection.Research.RowGraph.Passage
import PolygonDissection.Research.RowGraph.CircuitProduct
import PolygonDissection.Research.RowGraph.ThreeElements

/-! # Rational directions from three actual motions and two orientation witnesses -/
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

open Phase
variable {u b c : ℂ}

/-- Two reference motions of opposite sign leave at most one new
rotation. Its coefficient is taken relative to the reference of
the same sign. -/
theorem three_axes (three : Fintype.card K = 3) (signs : ∀ e, ∃ k, mirror (f k) = e) :
    ∃ b c u : ℂ, ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖u‖ = 1 ∧
      ∀ k, Same u (axis (f k)) (if mirror (f k) then c else b) := by
  obtain ⟨i,plus⟩ := signs false
  obtain ⟨j,minus⟩ := signs true
  have ne : i ≠ j := by rintro rfl;rw [plus] at minus;contradiction
  obtain ⟨k,_,_,all⟩ := third_of_three three ne
  let t := if mirror (f k) then axis (f j) else axis (f i)
  have n : ‖t‖ = 1 := by unfold t;split <;> rw [axis_norm]
  refine ⟨_,_,axis (f k) / t,axis_norm (f i),axis_norm (f j),by rw [norm_div,axis_norm,n,div_one],?_⟩
  intro l
  rcases all l with rfl|rfl|rfl
  · exact ⟨0,by simp [plus]⟩
  · exact ⟨0,by simp [minus]⟩
  exact ⟨1,by rw [zpow_one]; exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [n];simp))).symm⟩

variable (nb : ‖b‖ = 1) (nc : ‖c‖ = 1) (nu : ‖u‖ = 1)
    (axes : ∀ k, Same u (axis (f k)) (if mirror (f k) then c else b))

include nb nc nu axes
theorem move_phase (d a) :
    Same u (D.readState (Phase.read b c) d a)
      (D.readState (Phase.read b c) ((N).move d) (!a)) :=
  D.read_move p _ (Phase.equiv nu) (fun i => respects nb nc nu _ (axes i)) d a

theorem phase_rotation (odd : 0 < (N).oddCycles) : IsOfFinOrder u := by
  have nz (d a) : D.readState (Phase.read b c) d a ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp only [readState,read_norm nb nc,D.away_norm]
    exact one_ne_zero
  exact cyclic ((N).half_turn _ nz (norm_ne_zero_iff.mp (by rw [nu];exact one_ne_zero))
    (D.move_phase p nb nc nu axes) (D.phase_link p b c) odd)

variable (ru : IsOfFinOrder u) (rh : IsOfFinOrder (b*c))
local notation "φ" => Phase.read b c

omit nb nu axes in
include rh in
theorem phase_iff (d : D.Intervals × Bool) (a : Bool) :
    IsOfFinOrder (D.readState φ d a) ↔ IsOfFinOrder (φ ((N).kind d.1) false (D.bearing d.1)) := by
  obtain ⟨i,t⟩ := d
  rw [D.read_port p,state_iff nc rh]
  cases t <;> simp [read_neg,root_minus]

include ru rh
theorem phase_block (i j) (e : (N).block i = (N).block j) :
    IsOfFinOrder (φ ((N).kind i) false (D.bearing i)) ↔ IsOfFinOrder (φ ((N).kind j) false (D.bearing j)) := by
  have r := ((N).block_eq i j).mp e
  clear e
  induction r with
  | rel x y h =>
    rcases h with rfl|rfl
    · rw [D.shore_next,D.bearing_next]
      split
      · rfl
      rw [read_neg,root_minus]
    have a := root_same ru (D.move_phase p nb nc nu axes (x,false) false)
    rw [D.phase_iff p nc rh,D.phase_iff p nc rh] at a
    exact a
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ a b => exact a.trans b

variable (A : RationalSides H) (B : RationalSides G)
include A B

/-- A single communicating row fixes both absolute phases. -/
theorem mixed_axes {l} (mix : ((N).part l).Both) : IsOfFinOrder b ∧ IsOfFinOrder c := by
  obtain ⟨i,li,ei,hi⟩ := ((N).meets_iff _ _).mp mix.1
  obtain ⟨j,lj,ej,hj⟩ := ((N).meets_iff _ _).mp mix.2
  have t := D.phase_block p nb nc nu axes ru rh _ _ (li.trans lj.symm)
  rw [hi,hj,right_root rh] at t
  exact left_root rh (D.bearing_fixed p A B ei) false (t.mpr (D.bearing_fixed p A B ej))

theorem rooted_blocks (mix : ∃ l, ((N).part l).Both)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true) :
    (∀ k, IsOfFinOrder (axis (f k))) ∧ ∀ x, D.cutEdge x = x → IsOfFinOrder (D.heading x) := by
  obtain ⟨l,hl⟩ := mix
  obtain ⟨rb,rc⟩ := D.mixed_axes p nb nc nu axes ru rh A B hl
  constructor
  · intro k
    apply (root_same ru (axes k)).mpr
    split
    · exact rc
    exact rb
  intro x e
  obtain ⟨i,h⟩ := D.base.surjective ⟨x,e⟩
  rw [← show (D.base i).val = x from congrArg Subtype.val h]
  have vis : ∃ a, ((N).part ((N).block i)).Meets a :=
    (out _).elim (fun h => ⟨_,h⟩) fun h => ⟨_,h⟩
  obtain ⟨a,s⟩ := vis
  obtain ⟨d,ld,ed,_⟩ := ((N).meets_iff _ _).mp s
  have t := D.phase_block p nb nc nu axes ru rh _ _ ld
  rw [read_root rb rc,read_root rb rc] at t
  exact t.mp (D.bearing_fixed p A B ed)

omit nb nc nu axes ru rh

/-- An odd closed circuit determines the order of the relative
rotation. A return only needs to preserve the order of two
exposed intervals. It may use arbitrarily many local joins. -/
theorem rational_of_passage (three : Fintype.card K = 3)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true)
    (mix : ∃ l, ((N).part l).Both) (odd : 0 < (N).oddCycles) (ord : (N).SameOrder true) :
    (∀ k, IsOfFinOrder (axis (f k))) ∧ ∀ x, D.cutEdge x = x → IsOfFinOrder (D.heading x) := by
  obtain ⟨b,c,u,nb,nc,nu,axes⟩ := three_axes three (D.passage_signs p ord)
  have r := D.phase_rotation p nb nc nu axes odd
  obtain ⟨i,j,t,hi,hj,⟨s,ei⟩,⟨v,ej⟩,pass⟩ := ord
  have eq := D.through_passage (i := i) (j := j) (t := t) (Y := Prop) p
    (fun k a z => IsOfFinOrder (Phase.read b c k a z))
    (fun k a z => propext (by simp only [read_neg,root_minus]))
    (fun l a z => propext (root_same r (respects nb nc nu (f l) (axes l) a z))) pass
  rw [hi,hj] at eq
  change IsOfFinOrder (D.bearing i) = IsOfFinOrder (b*c * conj (D.bearing j)) at eq
  have rx := D.bearing_fixed (d := (i,s)) p A B ei
  have ry := D.bearing_fixed (d := (j,v)) p A B ej
  dsimp only at rx ry
  have h : IsOfFinOrder (b*c) := (root_left (x := b*c) (root_bar.mpr ry)).mp (Eq.mp eq rx)
  exact D.rooted_blocks p nb nc nu axes r h A B mix out

/-- Two order witnesses, with no group closure or word hypothesis.
Only the sides of the two hosts are required to have rational turns.
A full coincidence can have arbitrary direction. -/
theorem rational_directions (three : Fintype.card K = 3)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true)
    (mix : ∃ l, ((N).part l).Both) (odd : 0 < (N).oddCycles)
    {i j} (hi : (N).kind i = true) (hj : (N).kind j = true)
    (ei : (N).join (i,false) = (i,false)) (ej : (N).join (j,false) = (j,false))
    (match' : (N).move (i,false) = (j,false)) :
    (∀ k, IsOfFinOrder (axis (f k))) ∧ ∀ x, D.cutEdge x = x → IsOfFinOrder (D.heading x) :=
  D.rational_of_passage p A B three out mix odd
    ⟨i,j,false,hi,hj,⟨_,ei⟩,⟨_,ej⟩,.inl match'⟩

end
end PolygonDissection.Research.RowGraph.Diagram
