import PolygonDissection.CellAngularCircle
import PolygonDissection.RigidRayGerm
import PolygonDissection.CellAngleAccounting
import PolygonDissection.LeafIncidentRays
import PolygonDissection.LeafCornerOccurrences

/-! Joint geometry/leaf interface. Imports the original leaf definitions
at their exact source blobs. No replacement of trueCorner, Corner,
raw edges, or the actual rigid maps. Unbuilt integration draft. -/
namespace PolygonDissection.LeafAngleSupply
open Set GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph
open CellOrientation CellAngleArc CellAngularFiber CellAngularCircle
open LeafRigidCorners LeafRawBridge LeafStraightRuns LeafTrueRunSegments
open LeafIncidentRays LeafCornerOccurrences
open DirectedAngle CellAngleAccounting RigidRayAction RigidRayGerm
open ProblemNormalization
noncomputable section
open scoped BigOperators

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → AffineSectorTransport.Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set AffineSectorTransport.Plane}
variable (D : Data n v s Q) (V : Finset AffineSectorTransport.Plane)
local notation "Plane" => AffineSectorTransport.Plane

variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩
    ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)
variable (hc : ∀ i, IsClosed (Q i))
variable (hreg : ∀ i, closure (interior (Q i))=Q i)
variable (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))

def rawAngle (d : Occurrence n s) : ℝ :=
  sectorAngle D (D.start d) ⟨d,rfl⟩

theorem prev_finish (d : Occurrence n s) :
    D.finish (D.phi.symm d)=D.start d := by
  rw [← D.phi_endpoint (D.phi.symm d),Equiv.apply_symm_apply]

theorem rawAngle_turn (d : Occurrence n s) :
    rawAngle D d=turn (displacement (D.finish d) (D.start d))
      (displacement (D.start (D.phi.symm d)) (D.start d)) := by
  unfold rawAngle sectorAngle
  rw [ccw_twin_prev D (D.start d) ⟨d,rfl⟩]
  change turn (displacement (D.finish d) (D.start d))
    (displacement (D.finish (D.twin (D.phi.symm d)))
      (D.start (D.twin (D.phi.symm d))))=_
  have h1 : D.start (D.twin (D.phi.symm d))=D.finish (D.phi.symm d) :=
    (D.twin_reverse _).1
  have h2 : D.finish (D.twin (D.phi.symm d))=D.start (D.phi.symm d) :=
    (D.twin_reverse _).2
  rw [h1,h2,prev_finish]

include hn hv hb hs hex hvmem hc hreg hdis in
/-- Discharge the neighborhood, left germ and raw avoidance premises
from the same exact witness used by LeafIncidentRays. -/
theorem full_local_sum (p : Plane) [Fintype (Fiber D p)] [Nonempty (Fiber D p)] :
    (∑ d : Fiber D p, sectorAngle D p d)=2*Real.pi := by
  exact actual_fiber_angle_sum D p
    (directed_left_all D V hn hv hb hs hex hc hreg) hc hdis
    (incident_neighborhood D V hex hb hvmem)
    (interior_avoids_raw V hb hex hc hreg hdis)

theorem displacement_ne (p a : Plane) (hne : p≠a) : displacement a p≠0 := by
  intro h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  apply hne
  apply Prod.ext
  · change a.1-p.1=0 at hx
    exact (sub_eq_zero.mp hx).symm
  · change a.2-p.2=0 at hy
    exact (sub_eq_zero.mp hy).symm

include hn hv hb hs hex hvmem in
/-- At a flat raw occurrence the existing leaf direction law gives
opposite outward rays. The converse uses the same local frontier
and the already proved positive_join_cover, not a new corner notion. -/
theorem flat_iff (d : Occurrence n s) :
    ¬ trueCorner (Q d.1) (D.start d) ↔ rawAngle D d=Real.pi := by
  let e := D.phi.symm d
  let p := D.start d
  let a := D.start e
  let b := D.finish d
  have hp : D.finish e=p := prev_finish D d
  have he : D.phi e=d := D.phi.apply_symm_apply d
  have ho : e.1=d.1 := rfl
  have hap : a≠p := by
    change D.start e≠p
    rw [← hp]
    exact D.nondegenerate e.1 e.2
  have hpb : p≠b := D.nondegenerate d.1 d.2
  have hfront : p∈frontier (Q d.1) :=
    cell_boundary V hb hex d (endpoint_membership D V hex d).1.1
  rw [rawAngle_turn]
  change ¬ trueCorner (Q d.1) p ↔ turn (displacement b p) (displacement a p)=Real.pi
  rw [turn_pi_iff_opposite _ _ (displacement_ne p b hpb) (displacement_ne p a hap.symm)]
  constructor
  · intro hf
    have hf' : ¬ trueCorner (Q e.1) (D.finish e) := by rwa [ho,hp]
    obtain ⟨k,hk,hx,hy⟩ := raw_flat_forward D V hn hv hb hs hex hvmem e hf'
    rw [he,hp] at hx hy
    change b.1-p.1=k*(p.1-a.1) at hx
    change b.2-p.2=k*(p.2-a.2) at hy
    refine ⟨k⁻¹,inv_pos.mpr hk,?_⟩
    apply Complex.ext
    · simp only [displacement,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.neg_re,Complex.neg_im,zero_mul,sub_zero]
      rw [hx]
      field_simp [hk.ne'] <;> ring
    · simp only [displacement,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.neg_re,Complex.neg_im,zero_mul,add_zero]
      rw [hy]
      field_simp [hk.ne'] <;> ring
  · rintro ⟨k,hk,h⟩
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    simp only [displacement,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.neg_re,Complex.neg_im,zero_mul,sub_zero,add_zero] at hx hy
    have hx' : a.1-p.1=k*(p.1-b.1) := by linarith [hx]
    have hy' : a.2-p.2=k*(p.2-b.2) := by linarith [hy]
    have hden : 0<1+k := by linarith
    let t := k/(1+k)
    have ht : 0<t := div_pos hk hden
    have ht1 : t<1 := (div_lt_one hden).mpr (by linarith)
    have hmix : p=ProblemNormalization.mix a b t := by
      rw [mix_eq_edgePoint]
      apply Prod.ext
      · change p.1=a.1+t*(b.1-a.1)
        dsimp [t]
        field_simp [hden.ne'] <;> linarith only [hx']
      · change p.2=a.2+t*(b.2-a.2)
        dsimp [t]
        field_simp [hden.ne'] <;> linarith only [hy']
    have hab : a≠b := by
      intro h'
      have h'' : p=a := by
        rw [← h'] at hmix
        simpa [mix_eq_edgePoint,edgePoint] using hmix
      exact hap h''.symm
    have hcover : edgeSet a b ⊆ edgeSet a p ∪ edgeSet p b := by
      apply positive_join_cover a p b k⁻¹ (inv_pos.mpr hk)
      · have he' : p.1-a.1=k*(b.1-p.1) := by linarith only [hx']
        rw [he']
        field_simp [hk.ne'] <;> ring
      · have he' : p.2-a.2=k*(b.2-p.2) := by linarith only [hy']
        rw [he']
        field_simp [hk.ne'] <;> ring
    have hpm : p∈segment ℝ a b := by
      rw [← SimplePolygonLocal.edgeSet_eq_segment]
      exact ⟨t,⟨ht.le,ht1.le⟩,by rw [← mix_eq_edgePoint,← hmix]⟩
    have hA : edgeSet a p ⊆ segment ℝ a b := by
      rw [SimplePolygonLocal.edgeSet_eq_segment]
      exact (_root_.convex_segment (𝕜 := ℝ) a b).segment_subset (left_mem_segment ℝ a b) hpm
    have hB : edgeSet p b ⊆ segment ℝ a b := by
      rw [SimplePolygonLocal.edgeSet_eq_segment]
      exact (_root_.convex_segment (𝕜 := ℝ) a b).segment_subset hpm (right_mem_segment ℝ a b)
    obtain ⟨U,hU,hpU,hlocal⟩ := incident_neighborhood D V hex hb hvmem d
    have hsa : occurrenceSet v s e=edgeSet a p := by rw [occurrence_support,hp]
    have hsb : occurrenceSet v s d=edgeSet p b := occurrence_support D d
    have hl : locallyStraight (Q d.1) p := by
      refine ⟨U,hU,hpU,a,b,hab,⟨t,ht,ht1,hmix⟩,?_⟩
      ext x
      constructor
      · rintro ⟨hf,hU'⟩
        rcases hlocal x hU' hf with hx|hx
        · exact ⟨hB (hsb ▸ hx),hU'⟩
        · exact ⟨hA (hsa ▸ hx),hU'⟩
      · rintro ⟨hx,hU'⟩
        have hx' : x∈edgeSet a b := by rwa [SimplePolygonLocal.edgeSet_eq_segment]
        rcases hcover hx' with h|h
        · have hf := cell_boundary V hb hex e (hsa.symm ▸ h)
          rw [ho] at hf
          exact ⟨hf,hU'⟩
        · exact ⟨cell_boundary V hb hex d (hsb.symm ▸ h),hU'⟩
    exact fun htrue => htrue.2 hl

include hn hv hb hs hex hvmem in
theorem true_iff (d : Occurrence n s) :
    trueCorner (Q d.1) (D.start d) ↔ rawAngle D d≠Real.pi := by
  classical
  simpa only [not_not] using not_congr (flat_iff D V hn hv hb hs hex hvmem d)

include hn hv hb hs hex hc hreg in
theorem outward_right_germ (d : Occurrence n s) (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    SideAt (Q d.1) (D.start d) (D.start (D.phi.symm d))
      (edgePoint (D.start d) (D.start (D.phi.symm d)) t) false := by
  let e := D.phi.symm d
  have h := directed_left_all D V hn hv hb hs hex hc hreg e (1-t)
    (by linarith) (by linarith)
  have h' := sideAt_reverse (Q e.1) (D.start e) (D.finish e) _ true h
  have he : edgePoint (D.start e) (D.finish e) (1-t)=
      edgePoint (D.finish e) (D.start e) t := by
    apply Prod.ext <;> dsimp [edgePoint] <;> ring
  rw [he,show D.finish e=D.start d from prev_finish D d] at h'
  exact h'

/-- The intrinsic corner angle is selected by the already existing
coordinate equivalence, not a fresh angular matching. -/
def cornerAngle (x : Corner D) : ℝ := rawAngle D x.val


include hb hex in
/-- Both actual outward segments lie on the frontier of their owner. -/
theorem raw_boundary_rays (d : Occurrence n s) :
    edgeSet (D.start d) (D.finish d) ⊆ frontier (Q d.1) ∧
    edgeSet (D.start d) (D.start (D.phi.symm d)) ⊆ frontier (Q d.1) := by
  constructor
  · rw [← occurrence_support D d]
    exact cell_boundary V hb hex d
  · rw [SimplePolygonLocal.edgeSet_eq_segment,segment_symm,
      ← SimplePolygonLocal.edgeSet_eq_segment,← prev_finish D d,
      ← occurrence_support D (D.phi.symm d)]
    exact cell_boundary V hb hex (D.phi.symm d)

include hb hex hvmem in
/-- Reuse the leaf boundary-ray localization for both images of the
original rays. This supplies the unordered candidate premise of
RigidRayGerm.congruent_sector. The actual target ray order is derived
there from the side germs, not assumed here. -/
theorem mapped_candidate (d : Occurrence n s)
    (f : ProblemStatement.RigidMotion) (P : Set Plane) (p x : Plane)
    (howner : Q d.1=f.toEquiv '' P) (hp : D.start d=f.toEquiv p)
    (hne : p≠x) (hseg : edgeSet p x ⊆ frontier P) :
    ∃ c : Plane, (c=D.finish d ∨ c=D.start (D.phi.symm d)) ∧
      ∃ k : ℝ, 0<k ∧
        c.1-(f.toEquiv p).1=k*((f.toEquiv x).1-(f.toEquiv p).1) ∧
        c.2-(f.toEquiv p).2=k*((f.toEquiv x).2-(f.toEquiv p).2) := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  have hfront : f.toEquiv '' frontier P=frontier (Q d.1) := by
    rw [howner]
    exact H.image_frontier P
  have hseg' : edgeSet (D.start d) (f.toEquiv x) ⊆ frontier (Q d.1) := by
    rw [hp,SimplePolygonLocal.edgeSet_eq_segment,
      ← image_segment_of_scaleLaw f.toEquiv 1 (rigid_scale f) p x]
    rw [← hfront]
    apply Set.image_mono
    rwa [← SimplePolygonLocal.edgeSet_eq_segment]
  obtain ⟨c,hc,k,hk,hx,hy⟩ := boundary_segment_ray D V hex hb hvmem d
    (f.toEquiv x) (fun h => hne (f.toEquiv.injective (hp.symm.trans h.symm))) hseg'
  rw [hp] at hx hy
  refine ⟨c,hc,k⁻¹,inv_pos.mpr hk,?_,?_⟩
  · rw [hx]
    field_simp [hk.ne']
  · rw [hy]
    field_simp [hk.ne']

end
end PolygonDissection.LeafAngleSupply
