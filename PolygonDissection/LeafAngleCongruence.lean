import PolygonDissection.LeafAngleSupply

/-! The two actual raw representatives of a congruent owner-tagged
corner have the same numerical angle. No independent corner pairing
or choice of rigid motion. Draft on the integration snapshot. -/
namespace PolygonDissection.LeafAngleCongruence
open Set GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellAngleArc CellOrientation LeafAngleSupply LeafRigidCorners
open RigidRayAction RigidRayGerm ProblemNormalization
noncomputable section
local notation "Plane" => AffineSectorTransport.Plane

variable {I J : Type*} [Fintype I] [Fintype J]
  {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  {n' : J → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : J → Set Plane}

theorem raw_congruent_angle
    (D : Data n v s Q) (E : Data n' v' s' Q')
    (V W : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hb' : ∀ i, frontier (Q' i)=⋃ j, ProblemStatement.edge (v' i) j)
    (hex' : ∀ i j t, t∈s' i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v' i j) (v' i (ProblemStatement.next j)) t∈W)
    (hvmem' : ∀ i j, v' i j∈W)
    (d : Occurrence n s) (e : Occurrence n' s')
    (f : ProblemStatement.RigidMotion)
    (howner : Q' e.1=f.toEquiv '' Q d.1)
    (hp : E.start e=f.toEquiv (D.start d))
    (hl : ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hr : ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.start (D.phi.symm d))
        (edgePoint (D.start d) (D.start (D.phi.symm d)) t) false)
    (hl' : ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q' e.1) (E.start e) (E.finish e)
        (edgePoint (E.start e) (E.finish e) t) true)
    (hr' : ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q' e.1) (E.start e) (E.start (E.phi.symm e))
        (edgePoint (E.start e) (E.start (E.phi.symm e)) t) false) :
    rawAngle E e=rawAngle D d := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  have hH : ∀ x, H x=f.toEquiv x := fun _ => rfl
  have hne : D.start d≠D.start (D.phi.symm d) := by
    rw [← prev_finish D d]
    exact (D.nondegenerate (D.phi.symm d).1 (D.phi.symm d).2).symm
  have hseg := raw_boundary_rays D V hb hex d
  have hm (x : Plane) (hx : x=D.finish d ∨ x=D.start (D.phi.symm d)) :
      ∃ c : Plane, (c=E.finish e ∨ c=E.start (E.phi.symm e)) ∧
        ∃ k : ℝ, 0<k ∧
          c.1-(H (D.start d)).1=k*((H x).1-(H (D.start d)).1) ∧
          c.2-(H (D.start d)).2=k*((H x).2-(H (D.start d)).2) := by
    rcases hx with hx|hx
    · subst x
      exact mapped_candidate E W hb' hex' hvmem' e f (Q d.1)
        (D.start d) (D.finish d) howner hp (D.nondegenerate d.1 d.2) hseg.1
    · subst x
      exact mapped_candidate E W hb' hex' hvmem' e f (Q d.1)
        (D.start d) (D.start (D.phi.symm d)) howner hp hne hseg.2
  have hL : ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' Q d.1) (H (D.start d)) (E.finish e)
        (edgePoint (H (D.start d)) (E.finish e) t) true := by
    simpa only [hH,← hp,← howner] using hl'
  have hR : ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' Q d.1) (H (D.start d)) (E.start (E.phi.symm e))
        (edgePoint (H (D.start d)) (E.start (E.phi.symm e)) t) false := by
    simpa only [hH,← hp,← howner] using hr'
  have h := congruent_sector f H hH (Q d.1) (D.start d)
    (D.finish d) (D.start (D.phi.symm d)) (E.finish e)
    (E.start (E.phi.symm e)) (D.nondegenerate d.1 d.2) hne hl hr hL hR hm
  rw [rawAngle_turn,rawAngle_turn]
  simpa only [hH,← hp] using h

end
end PolygonDissection.LeafAngleCongruence
