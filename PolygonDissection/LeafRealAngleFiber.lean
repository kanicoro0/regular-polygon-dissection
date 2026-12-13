import PolygonDissection.LeafAngleDemand
import PolygonDissection.LeafAngleCongruence

/-! The local retained angular fiber and the real intrinsic corners
are the same individuals. This adapter uses the existing coordinate
bijection, including its inverse; it does not choose another raw
occurrence or create a new subdivision. The exterior owner is none. -/
namespace PolygonDissection.LeafRealAngleFiber
open scoped BigOperators
open Set ProblemStatement CellOwnerWitness CellFaceOrder DirectedCells
open LeafRigidCorners LeafCornerOccurrences CellAngularFiber LeafAngleSupply LeafAngleDemand CellAngleAccounting
noncomputable section

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
variable (D : Data n v s Q)
variable (e : Corner D ≃ IntrinsicCorner Q)
variable (he : ∀ d, e d = cornerCoordinates D d)

abbrev RealCorner := IntrinsicCorner (fun i : A => Q (some i))

def liftCorner (c : RealCorner (Q := Q)) : IntrinsicCorner Q :=
  ⟨(some c.val.1,c.val.2),c.property⟩

def raw (c : RealCorner (Q := Q)) : Corner D :=
  e.symm (liftCorner c)

include he in
theorem raw_coordinates (c : RealCorner (Q := Q)) :
    (raw D e c).val.1 = some c.val.1 ∧ D.start (raw D e c).val = c.val.2 := by
  have h := e.apply_symm_apply (liftCorner c)
  change e (raw D e c) = liftCorner c at h
  rw [he] at h
  have h' := congrArg (fun z : IntrinsicCorner Q => z.val) h
  exact ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩

theorem raw_injective : Function.Injective (raw D e) := by
  intro a b h
  have h' := e.symm.injective h
  have h'' := congrArg (fun z : IntrinsicCorner Q => z.val) h'
  apply Subtype.ext
  have hh : (some a.val.1, a.val.2) = (some b.val.1, b.val.2) := h''
  have hpos : a.val.2 = b.val.2 := congrArg (fun z : Option A × Plane => z.2) hh
  exact Prod.ext (Option.some.inj (congrArg Prod.fst hh)) hpos

include he in
/-- Restrict the old coordinate equivalence to one point and real
owners. The image is exactly the retained fiber, not just a subset. -/
theorem raw_covers_kept (p : Plane) (d : Fiber D p) (hd : d.val.1 ≠ none ∧ trueCorner (Q d.val.1) p) :
    ∃ c : RealCorner (Q := Q), c.val.2 = p ∧ (raw D e c).val = d.val := by
  cases hown : d.val.1 with
  | none => exact False.elim (hd.1 hown)
  | some i =>
    have hc : trueCorner (Q (some i)) p := by simpa [hown] using hd.2
    let c : RealCorner (Q := Q) := ⟨(i,p),hc⟩
    let d' : Corner D := ⟨d.val,by rw [d.property]; exact hd.2⟩
    refine ⟨c,rfl,?_⟩
    have hh : raw D e c = d' := by
      apply e.injective
      change e (e.symm (liftCorner c)) = e d'
      rw [Equiv.apply_symm_apply,he]
      apply Subtype.ext
      exact Prod.ext hown.symm d.property.symm
    exact congrArg Subtype.val hh

variable [Fintype (RealCorner (Q := Q))]

include he in
/-- Arbitrary weight reindexing: use once with centered angular
weights and once with the constant one to obtain the exact degree.
No geometric angle theorem is invoked by this enumeration step. -/
theorem sum_at_point {M : Type*} [AddCommMonoid M] (p : Plane)
    [Fintype (Fiber D p)] (w : Occurrence n s → M) :
    (∑ c : RealCorner (Q := Q), if c.val.2 = p then w (raw D e c).val else 0) =
      ∑ d ∈ trueSectors D p, w d.val := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun c hc =>
    (⟨(raw D e c).val,(raw_coordinates D e he c).2.trans
      (Finset.mem_filter.mp hc).2⟩ : Fiber D p))
  · intro c hc
    have hco := raw_coordinates D e he c
    apply (mem_trueSectors D p _).mpr
    constructor
    · rw [hco.1]
      simp
    · change trueCorner (Q (raw D e c).val.1) p
      have hpos := hco.2.trans (Finset.mem_filter.mp hc).2
      exact hpos ▸ (raw D e c).property
  · intro a ha b hb h
    apply raw_injective D e
    apply Subtype.ext
    exact congrArg (fun d : Fiber D p => d.val) h
  · intro d hd
    obtain ⟨c,hp,hraw⟩ := raw_covers_kept D e he p d ((mem_trueSectors D p d).mp hd)
    refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,?_⟩
    exact Subtype.ext hraw
  · intro c hc
    rfl

def realAngle (c : RealCorner (Q := Q)) : ℝ :=
  rawAngle D (raw D e c).val / (Real.pi/6)

include he in
/-- Reindex the already supplied centered demand, not a second
local balance calculation. Normalized angles use the same rawAngle
as LeafAngleCongruence and CellAngleAccounting. -/
theorem local_centered_sum (p : Plane) [Fintype (Fiber D p)] :
    (∑ c : RealCorner (Q := Q), if c.val.2=p then realAngle D e c-6 else 0) =
      ∑ d ∈ trueSectors D p, shifted (sectorAngle D p d) := by
  classical
  change (∑ c : RealCorner (Q := Q), if c.val.2=p then
    shifted (rawAngle D (raw D e c).val) else 0) = _
  rw [sum_at_point D e he p (fun d => shifted (rawAngle D d))]
  apply Finset.sum_congr rfl
  intro d _
  rw [angle_on_fiber]

include he in
/-- The same reindexing supplies degree independently of the weight
sum; a flat T-junction is not erased from the demand. -/
theorem local_degree (p : Plane) [Fintype (Fiber D p)] :
    (∑ c : RealCorner (Q := Q), if c.val.2=p then (1:Nat) else 0) =
      (trueSectors D p).card := by
  classical
  rw [sum_at_point D e he p (fun _ => (1:Nat))]
  simp


/- A coordinate equivalence obtained from the original raw
subdivision. The real-owner restriction is the same one used for
the actual VD edge labels. -/
section ActualEquiv
open GeometricSubdivision LocalPolygonGeometry

def actualEquiv (V : Finset Plane)
    (hn : ∀ i, 3≤n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hs : ∀ i k l, k≠l → ∀ x∈ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧
      (x=v i l ∨ x=v i (ProblemStatement.next l)))
    (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hvmem : ∀ i j, v i j∈V) : Corner D ≃ IntrinsicCorner Q :=
  Equiv.ofBijective (cornerCoordinates D)
    (cornerCoordinates_bijective D V hn hv hb hs hex hvmem)

end ActualEquiv

section Congruence
open GeometricSubdivision LocalPolygonGeometry CellOrientation
open LeafAngleCongruence

variable {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : Option A → Set Plane}
variable (D' : Data n' v' s' Q') (e' : Corner D' ≃ IntrinsicCorner Q')
variable (he' : ∀ d, e' d=cornerCoordinates D' d)

include he he' in
/-- The two numerical reads for matching intrinsic corners agree.
The match uses the actual owner and position, not raw dart numbers
or a separately chosen correspondence of angles. -/
theorem realAngle_congruent
    (V W : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hb' : ∀ i, frontier (Q' i)=⋃ j, ProblemStatement.edge (v' i) j)
    (hex' : ∀ i j t, t∈s' i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v' i j) (v' i (ProblemStatement.next j)) t∈W)
    (hvmem' : ∀ i j, v' i j∈W)
    (c : RealCorner (Q := Q)) (c' : RealCorner (Q := Q'))
    (f : ProblemStatement.RigidMotion)
    (howner : c'.val.1=c.val.1)
    (hpiece : Q' (some c.val.1)=f.toEquiv '' Q (some c.val.1))
    (hp : c'.val.2=f.toEquiv c.val.2)
    (hl : ∀ d : Occurrence n s, ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hr : ∀ d : Occurrence n s, ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.start (D.phi.symm d))
        (edgePoint (D.start d) (D.start (D.phi.symm d)) t) false)
    (hl' : ∀ d : Occurrence n' s', ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q' d.1) (D'.start d) (D'.finish d)
        (edgePoint (D'.start d) (D'.finish d) t) true)
    (hr' : ∀ d : Occurrence n' s', ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q' d.1) (D'.start d) (D'.start (D'.phi.symm d))
        (edgePoint (D'.start d) (D'.start (D'.phi.symm d)) t) false) :
    realAngle D' e' c'=realAngle D e c := by
  let d := (raw D e c).val
  let d' := (raw D' e' c').val
  have h1 := raw_coordinates D e he c
  have h2 := raw_coordinates D' e' he' c'
  have hown : Q' d'.1=f.toEquiv '' Q d.1 := by
    change Q' (raw D' e' c').val.1=f.toEquiv '' Q (raw D e c).val.1
    rw [h1.1,h2.1,howner,hpiece]
  have hpos : D'.start d'=f.toEquiv (D.start d) := by
    change D'.start (raw D' e' c').val=f.toEquiv (D.start (raw D e c).val)
    rw [h1.2,h2.2,hp]
  have h := raw_congruent_angle D D' V W hb hex hb' hex' hvmem'
    d d' f hown hpos (hl d) (hr d) (hl' d') (hr' d')
  unfold realAngle
  change rawAngle D' d'/(Real.pi/6)=rawAngle D d/(Real.pi/6)
  rw [h]

end Congruence

end
end PolygonDissection.LeafRealAngleFiber
