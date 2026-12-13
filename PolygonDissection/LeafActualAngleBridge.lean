import PolygonDissection.LeafVDAngleBalance

/-! Final readout adapter for the two existing raw witnesses.
Use the joint angle supplier, the existing intrinsic corner correspondence
and the existing VD edge labels. This file contains no angle geometry,
new matching, independent numbering, or duplicate incidence proof. -/
namespace PolygonDissection.LeafActualAngleBridge
open Set ProblemStatement GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellOrientation CellAngleArc
open LeafRigidCorners LeafCornerOccurrences LeafRealAngleFiber
open LeafAngleSupply LeafAngleCongruence LeafAngleDemand CellAngleAccounting
open CellAngularFiber LeafActualCongruence LeafActualVD LeafVDAngleBalance
open scoped BigOperators
noncomputable section

/-- The actual VD vertex set is precisely the set of tagged
points with a true corner in some piece. This identification
uses either endpoint of the existing true edges. -/
theorem tagged_mem_iff_true
    {B X Y : Type*} {P Q : B → Set Plane}
    (E : EdgeSystem P X) (F : EdgeSystem Q Y)
    (hE : ∀ i p, trueCorner (P i) p → ∃ x, E.owner x = i ∧ E.p x = p)
    (hF : ∀ i p, trueCorner (Q i) p → ∃ y, F.owner y = i ∧ F.p y = p)
    (side : Bool) (p : Plane) :
    (side, p) ∈ LeafActualVD.V E F ↔
      ∃ i, trueCorner ((if side then Q else P) i) p := by
  constructor
  · rintro ⟨⟨x | y, e⟩, h⟩
    · have h' : (false, if e then E.q x else E.p x) = (side, p) := h
      obtain ⟨hs, hp⟩ := Prod.mk.inj h'
      subst side
      refine ⟨E.owner x, ?_⟩
      rw [← hp]
      cases e
      · exact (E.edge x).2.1
      · exact (E.edge x).2.2.1
    · have h' : (true, if e then F.q y else F.p y) = (side, p) := h
      obtain ⟨hs, hp⟩ := Prod.mk.inj h'
      subst side
      refine ⟨F.owner y, ?_⟩
      rw [← hp]
      cases e
      · exact (F.edge y).2.1
      · exact (F.edge y).2.2.1
  · rintro ⟨i, h⟩
    cases side
    · obtain ⟨x, _, hp⟩ := hE i p h
      exact ⟨(Sum.inl x, false), Prod.ext rfl hp⟩
    · obtain ⟨y, _, hp⟩ := hF i p h
      exact ⟨(Sum.inr y, false), Prod.ext rfl hp⟩

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
  {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {R : Option A → Set Plane}
variable (D : Data n v s Q) (D' : Data n' v' s' R)
variable (e : Corner D ≃ IntrinsicCorner Q)
variable (e' : Corner D' ≃ IntrinsicCorner R)
variable (he : ∀ d, e d = cornerCoordinates D d)
variable (he' : ∀ d, e' d = cornerCoordinates D' d)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q (some i) = R (some i))

include he he' in
/-- The two selected raw darts correspond under precisely the rigid
map used in the actual VD edge label. Do not transport an entire
true edge merely to get its angle. -/
theorem actual_corner_angle_congr
    (V W : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hb' : ∀ i, frontier (R i)=⋃ j, ProblemStatement.edge (v' i) j)
    (hex' : ∀ i j t, t∈s' i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v' i j) (v' i (ProblemStatement.next j)) t∈W)
    (hvmem' : ∀ i j, v' i j∈W)
    (hL : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hR : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.start (D.phi.symm d))
        (edgePoint (D.start d) (D.start (D.phi.symm d)) t) false)
    (hL' : ∀ (d : Occurrence n' s') (t : ℝ), 0<t → t<1 →
      SideAt (R d.1) (D'.start d) (D'.finish d)
        (edgePoint (D'.start d) (D'.finish d) t) true)
    (hR' : ∀ (d : Occurrence n' s') (t : ℝ), 0<t → t<1 →
      SideAt (R d.1) (D'.start d) (D'.start (D'.phi.symm d))
        (edgePoint (D'.start d) (D'.start (D'.phi.symm d)) t) false)
    (c : RealCorner (Q := Q)) :
    realAngle D' e' (intrinsicCongr f hf c) = realAngle D e c := by
  let c' := intrinsicCongr f hf c
  let d := (raw D e c).val
  let d' := (raw D' e' c').val
  have h := raw_coordinates D e he c
  have h' := raw_coordinates D' e' he' c'
  have ho : R d'.1 = (f c.val.1).toEquiv '' Q d.1 := by
    change R (raw D' e' c').val.1 =
      (f c.val.1).toEquiv '' Q (raw D e c).val.1
    rw [h.1,h'.1]
    change R (some c.val.1) = (f c.val.1).toEquiv '' Q (some c.val.1)
    exact (hf c.val.1).symm
  have hp : D'.start d' = (f c.val.1).toEquiv (D.start d) := by
    change D'.start (raw D' e' c').val =
      (f c.val.1).toEquiv (D.start (raw D e c).val)
    rw [h.2,h'.2]
    rfl
  have hang := raw_congruent_angle D D' V W hb hex hb' hex' hvmem'
    d d' (f c.val.1) ho hp (hL d) (hR d) (hL' d') (hR' d')
  change rawAngle D' d' / (Real.pi/6) = rawAngle D d / (Real.pi/6)
  rw [hang]

include he in
/-- The local centered sum and the retained degree are read from the
same actual raw fiber, through its existing coordinate equivalence.
The geometric integer supplier is LeafAngleDemand; do not repeat
its flat/exterior calculation. -/
theorem read_local (p : Plane)
    [Fintype (RealCorner (Q := Q))] [Fintype (Fiber D p)]
    (b : ℤ) (h : (∑ d ∈ trueSectors D p, shifted (sectorAngle D p d)) = (b : ℝ)) :
    (∑ c : RealCorner (Q := Q), if c.val.2 = p then realAngle D e c - 6 else 0) =
      (b : ℝ) ∧
    (∑ c : RealCorner (Q := Q), if c.val.2 = p then (1:ℕ) else 0) =
      (trueSectors D p).card :=
  ⟨(local_centered_sum D e he p).trans h,local_degree D e he p⟩

include he in
/-- Presence in the true-sector fiber is tested without choosing a
particular outgoing edge or identifying any two owners. -/
theorem trueSectors_nonempty_iff (p : Plane) [Fintype (Fiber D p)] :
    (trueSectors D p).Nonempty ↔ ∃ i : A, trueCorner (Q (some i)) p := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨hne, ht⟩ := (mem_trueSectors D p d).mp hd
    cases ho : d.val.1 with
    | none => exact (hne ho).elim
    | some i => exact ⟨i, ho ▸ ht⟩
  · rintro ⟨i, hi⟩
    let c : IntrinsicCorner Q := ⟨(some i, p),hi⟩
    let d := e.symm c
    have h := he d
    change e (e.symm c) = cornerCoordinates D d at h
    rw [e.apply_symm_apply] at h
    have hv := congrArg (fun a : IntrinsicCorner Q => a.val) h.symm
    have hp : D.start d.val = p := congrArg Prod.snd hv
    have ho : d.val.1 = some i := congrArg Prod.fst hv
    refine ⟨⟨d.val,hp⟩,(mem_trueSectors D p _).mpr ⟨?_,?_⟩⟩
    · change d.val.1 ≠ none
      rw [ho]
      exact Option.some_ne_none _
    · change trueCorner (Q d.val.1) p
      exact hp ▸ d.property

/- The old VDAngleBalance consumer takes normalized angles. Use
the two actual readouts as these very functions and transfer the
joint raw sums, with one placement sign. -/
section VD
variable {X Y : Type*}
variable (E : EdgeSystem (fun i : A => Q (some i)) X)
variable (F : EdgeSystem (fun i : A => R (some i)) Y)
variable (hstart : ∀ i p, trueCorner (Q (some i)) p → ∃ x, E.owner x = i ∧ E.p x = p)
variable [Fintype (Edge E F f)] [Fintype (LeafActualVD.V E F)]
variable [Fintype (RealCorner (Q := Q))] [Fintype (RealCorner (Q := R))]
variable [∀ p : Plane, Fintype (Fiber D p)]
variable [∀ p : Plane, Fintype (Fiber D' p)]

include he he' hstart in
theorem demand_from_raw
    (hang : ∀ c : RealCorner (Q := Q),
      realAngle D' e' (intrinsicCongr f hf c) = realAngle D e c)
    (b : LeafActualVD.V E F → ℤ)
    (hT : ∀ z : LeafActualVD.V E F, z.val.1 = false →
      (∑ d ∈ trueSectors D z.val.2, shifted (sectorAngle D z.val.2 d)) = (b z : ℝ))
    (hS : ∀ z : LeafActualVD.V E F, z.val.1 = true →
      (∑ d ∈ trueSectors D' z.val.2, shifted (sectorAngle D' z.val.2 d)) = -(b z : ℝ)) :
    ∀ z, LeafComponentBalance.demand (src E F f hf) (dst E F f hf)
      (weight E F f hf (realAngle D e)) z = (b z : ℝ) := by
  apply demand_of_local E F f hf hstart (realAngle D e) (realAngle D' e') hang b
  · intro z hz
    exact (local_centered_sum D e he z.val.2).trans (hT z hz)
  · intro z hz
    exact (local_centered_sum D' e' he' z.val.2).trans (hS z hz)

include he hstart in
/-- Degree readout uses the SAME edge bijection as the demand.
This adds only the constant-one instance of the existing reindexing. -/
theorem degree_T (z : LeafActualVD.V E F) (hz : z.val.1 = false) :
    LeafTreeSupport.degree (src E F f hf) (dst E F f hf) z =
      (trueSectors D z.val.2).card := by
  classical
  rw [← local_degree D e he z.val.2]
  unfold LeafTreeSupport.degree
  rw [← (Tcorner E F f hf hstart).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  have hs : src E F f hf a = z ↔
      (Tcorner E F f hf hstart a).val.2 = z.val.2 := by
    constructor
    · intro h
      exact congrArg (fun v : LeafActualVD.V E F => v.val.2) h
    · intro h
      apply Subtype.ext
      exact Prod.ext hz.symm h
  have hd : dst E F f hf a ≠ z := by
    intro h
    have hh := congrArg (fun v : LeafActualVD.V E F => v.val.1) h
    change true = z.val.1 at hh
    simp [hz] at hh
  simp [hs,hd]

include he' hstart in
theorem degree_S (z : LeafActualVD.V E F) (hz : z.val.1 = true) :
    LeafTreeSupport.degree (src E F f hf) (dst E F f hf) z =
      (trueSectors D' z.val.2).card := by
  classical
  rw [← local_degree D' e' he' z.val.2]
  unfold LeafTreeSupport.degree
  rw [← (Scorner E F f hf hstart).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  have hd : dst E F f hf a = z ↔
      (Scorner E F f hf hstart a).val.2 = z.val.2 := by
    constructor
    · intro h
      exact congrArg (fun v : LeafActualVD.V E F => v.val.2) h
    · intro h
      apply Subtype.ext
      exact Prod.ext hz.symm h
  have hs : src E F f hf a ≠ z := by
    intro h
    have hh := congrArg (fun v : LeafActualVD.V E F => v.val.1) h
    change false = z.val.1 at hh
    simp [hz] at hh
  simp [hs,hd]

end VD
end
end PolygonDissection.LeafActualAngleBridge

#print axioms PolygonDissection.LeafActualAngleBridge.actual_corner_angle_congr
#print axioms PolygonDissection.LeafActualAngleBridge.demand_from_raw
#print axioms PolygonDissection.LeafActualAngleBridge.degree_T
#print axioms PolygonDissection.LeafActualAngleBridge.degree_S

#print axioms PolygonDissection.LeafActualAngleBridge.tagged_mem_iff_true

#print axioms PolygonDissection.LeafActualAngleBridge.trueSectors_nonempty_iff
