import PolygonDissection.LeafIncidentRays
import PolygonDissection.LeafTruePermutation
import PolygonDissection.LeafCongruenceTransport

namespace PolygonDissection.LeafTrueEdgeCoverage
open Set ProblemStatement LeafRigidCorners LeafRawBridge LeafTrueEdges
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellKernelIntervals
open LeafCornerOccurrences LeafTrueRuns LeafStraightRuns LeafTrueRunSegments
open LeafIncidentRays LeafRayUniqueness LeafTruePermutation
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
variable (D : Data n v s Q) (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
  (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
  (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)


include hn hv hb hs hex hvmem in
theorem run_last_ratio (i : I) {a l : Occurrence n s} {m : ℕ}
    (h : Run D (trueCorner (Q i)) a l m) (ho : a.1 = i) :
    ∃ c : ℝ, 0 < c ∧
      (D.finish l).1-(D.start a).1 = c*((D.finish l).1-(D.start l).1) ∧
      (D.finish l).2-(D.start a).2 = c*((D.finish l).2-(D.start l).2) := by
  induction h with
  | single a => exact ⟨1,zero_lt_one,by ring,by ring⟩
  | @step a l m hmid tail ih =>
    obtain ⟨c,hc,hx,hy⟩ := ih ho
    obtain ⟨q,hq,hqx,hqy,_,_⟩ :=
      trueRun_chord D V hn hv hb hs hex hvmem i tail ho
    have hf : ¬ trueCorner (Q a.1) (D.finish a) := by rw [ho]; exact hmid
    obtain ⟨r,hr,hrx,hry⟩ := raw_flat_forward D V hn hv hb hs hex hvmem a hf
    rw [D.phi_endpoint] at hx hy hqx hqy
    have Hx : c*((D.finish l).1-(D.start l).1) =
        (q*r)*((D.finish a).1-(D.start a).1) := by
      rw [← hx,hqx,hrx]
      ring
    have Hy : c*((D.finish l).2-(D.start l).2) =
        (q*r)*((D.finish a).2-(D.start a).2) := by
      rw [← hy,hqy,hry]
      ring
    have hqr := mul_pos hq hr
    refine ⟨c+c/(q*r),add_pos hc (div_pos hc hqr),?_,?_⟩
    · have hfirst : (D.finish a).1-(D.start a).1 =
          (c/(q*r))*((D.finish l).1-(D.start l).1) := by
        field_simp [ne_of_gt hq,ne_of_gt hr]
        nlinarith only [Hx]
      calc
        _ = ((D.finish l).1-(D.finish a).1)+
            ((D.finish a).1-(D.start a).1) := by ring
        _ = _ := by rw [hx,hfirst]; ring
    · have hfirst : (D.finish a).2-(D.start a).2 =
          (c/(q*r))*((D.finish l).2-(D.start l).2) := by
        field_simp [ne_of_gt hq,ne_of_gt hr]
        nlinarith only [Hy]
      calc
        _ = ((D.finish l).2-(D.finish a).2)+
            ((D.finish a).2-(D.start a).2) := by ring
        _ = _ := by rw [hy,hfirst]; ring

include hn hv hb hs hex hvmem in
theorem trueEdge_from_corner (a : Corner D) (b : Plane)
    (he : trueEdge (Q a.val.1) (D.start a.val) b) :
    b = D.start (nextTrue D a).val ∨
      b = D.start ((truePerm D).symm a).val := by
  obtain ⟨z,hz,k,hk,hx,hy⟩ :=
    boundary_segment_ray D V hex hb hvmem a.val b he.1.symm
      (by rw [SimplePolygonLocal.edgeSet_eq_segment]; exact he.2.2.2.1)
  rcases hz with hz | hz
  · subst z
    obtain ⟨c,hc,hcx,hcy,_,_⟩ := trueRun_chord D V hn hv hb hs hex hvmem
      a.val.1 (trueRun_spec D a).1 rfl
    rw [← nextTrue_point D a] at hcx hcy
    exact Or.inl (trueEdge_same_ray _ _ _ _ he
      (nextTrue_edge D V hn hv hb hs hex hvmem a) (c/k) (div_pos hc hk)
      (by rw [hcx,hx]; field_simp [ne_of_gt hk] <;> ring)
      (by rw [hcy,hy]; field_simp [ne_of_gt hk] <;> ring))
  · subst z
    let p := (truePerm D).symm a
    have hp : nextTrue D p = a := (truePerm D).apply_symm_apply a
    have ho : p.val.1 = a.val.1 := (nextTrue_owner D p).symm.trans
      (congrArg (fun x : Corner D => x.val.1) hp)
    have hl : trueLast D p = D.phi.symm a.val := by
      apply D.phi.injective
      rw [Equiv.apply_symm_apply]
      exact congrArg Subtype.val hp
    have hfin : D.finish (trueLast D p) = D.start a.val := by
      rw [← nextTrue_point D p,hp]
    obtain ⟨c,hc,hcx,hcy⟩ := run_last_ratio D V hn hv hb hs hex hvmem
      p.val.1 (trueRun_spec D p).1 rfl
    rw [hfin,hl] at hcx hcy
    have hpe := nextTrue_edge D V hn hv hb hs hex hvmem p
    rw [hp,ho] at hpe
    have hrev : trueEdge (Q a.val.1) (D.start a.val) (D.start p.val) :=
      (LeafCongruenceTransport.edgeSwap Q
        ⟨(a.val.1,(D.start p.val,D.start a.val)),hpe⟩).property
    have hrevx : (D.start p.val).1-(D.start a.val).1 =
        c*((D.start (D.phi.symm a.val)).1-(D.start a.val).1) := by
      linarith only [hcx]
    have hrevy : (D.start p.val).2-(D.start a.val).2 =
        c*((D.start (D.phi.symm a.val)).2-(D.start a.val).2) := by
      linarith only [hcy]
    exact Or.inr (trueEdge_same_ray _ _ _ _ he hrev (c/k) (div_pos hc hk)
      (by rw [hrevx,hx]; field_simp [ne_of_gt hk] <;> ring)
      (by rw [hrevy,hy]; field_simp [ne_of_gt hk] <;> ring))

include hn hv hs hex hvmem in
theorem raw_incident_rays_distinct (d : Occurrence n s)
    (k : ℝ) (hk : 0 < k)
    (hx : (D.start (D.phi.symm d)).1-(D.start d).1 =
      k*((D.finish d).1-(D.start d).1))
    (hy : (D.start (D.phi.symm d)).2-(D.start d).2 =
      k*((D.finish d).2-(D.start d).2)) : False := by
  let p := D.start d
  let b := D.finish d
  let a := D.start (D.phi.symm d)
  let t := min 1 k / 2
  have ht : 0 < t := half_pos (lt_min zero_lt_one hk)
  have ht1 : t < 1 := by
    have h := min_le_left (1 : ℝ) k
    dsimp [t]
    linarith
  have htk : t < k := by
    have h := min_le_right (1 : ℝ) k
    dsimp [t]
    linarith
  have hu : 0 < t/k := div_pos ht hk
  have hu1 : t/k < 1 := (div_lt_one hk).mpr htk
  have he : edgePoint p b t = edgePoint p a (t/k) := by
    apply Prod.ext
    · change p.1+t*(b.1-p.1) = p.1+(t/k)*(a.1-p.1)
      change a.1-p.1 = k*(b.1-p.1) at hx
      rw [hx]
      field_simp [ne_of_gt hk] <;> ring
    · change p.2+t*(b.2-p.2) = p.2+(t/k)*(a.2-p.2)
      change a.2-p.2 = k*(b.2-p.2) at hy
      rw [hy]
      field_simp [ne_of_gt hk] <;> ring
  let z := edgePoint p b t
  have hz : z ∈ occurrenceSet v s d := by
    rw [occurrence_support D d]
    exact ⟨t,⟨ht.le,ht1.le⟩,rfl⟩
  have hback : D.finish (D.phi.symm d) = p := by
    rw [← D.phi_endpoint (D.phi.symm d),Equiv.apply_symm_apply]
  have hz' : z ∈ occurrenceSet v s (D.phi.symm d) := by
    rw [occurrence_support D (D.phi.symm d),hback,
      SimplePolygonLocal.edgeSet_eq_segment,segment_symm,
      ← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨t/k,⟨hu.le,hu1.le⟩,he.symm⟩
  have hne : p ≠ b := D.nondegenerate d.1 d.2
  have hzV : z ∉ V := by
    intro h
    have hm : z ∈ occurrenceSet v s d ∩ (V : Set Plane) := ⟨hz,h⟩
    rw [cell_endpoints D V hex d] at hm
    rcases mem_insert_iff.mp hm with h | h
    · have h0 : t = 0 := edgePoint_injective p b hne
        (by simpa [z,p,edgePoint] using h)
      linarith
    · have h1 : t = 1 := edgePoint_injective p b hne
        (by simpa [z,b,edgePoint] using mem_singleton_iff.mp h)
      linarith
  have ho : d.1 = (D.phi.symm d).1 := by
    have H : (D.phi (D.phi.symm d)).1 = (D.phi.symm d).1 := rfl
    simpa only [Equiv.apply_symm_apply] using H
  have hd := same_owner_eq V hn hv hs hex hvmem d (D.phi.symm d) ho z hzV hz hz'
  exact hne (by rw [← hd] at hback; exact hback.symm)

include hn hv hb hs hex hvmem in
theorem nextTrue_no_two_cycle (a : Corner D) :
    nextTrue D (nextTrue D a) ≠ a := by
  intro h
  let b := nextTrue D a
  have hb' : nextTrue D b = a := h
  have hl : trueLast D b = D.phi.symm a.val := by
    apply D.phi.injective
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val hb'
  have hf : D.finish (trueLast D b) = D.start a.val := by
    rw [← nextTrue_point D b,hb']
  obtain ⟨c,hc,hx,hy,_,_⟩ := trueRun_chord D V hn hv hb hs hex hvmem
    a.val.1 (trueRun_spec D a).1 rfl
  rw [← nextTrue_point D a] at hx hy
  obtain ⟨q,hq,hqx,hqy⟩ := run_last_ratio D V hn hv hb hs hex hvmem
    b.val.1 (trueRun_spec D b).1 rfl
  rw [hf,hl] at hqx hqy
  have hqx' : (D.start b.val).1-(D.start a.val).1 =
      q*((D.start (D.phi.symm a.val)).1-(D.start a.val).1) := by
    linarith only [hqx]
  have hqy' : (D.start b.val).2-(D.start a.val).2 =
      q*((D.start (D.phi.symm a.val)).2-(D.start a.val).2) := by
    linarith only [hqy]
  change (D.start b.val).1-(D.start a.val).1 = _ at hx
  change (D.start b.val).2-(D.start a.val).2 = _ at hy
  apply raw_incident_rays_distinct D V hn hv hs hex hvmem a.val (c/q) (div_pos hc hq)
  · field_simp [ne_of_gt hq]
    nlinarith only [hx,hqx']
  · field_simp [ne_of_gt hq]
    nlinarith only [hy,hqy']

end
end PolygonDissection.LeafTrueEdgeCoverage

