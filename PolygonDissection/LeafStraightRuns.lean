import PolygonDissection.LeafTrueRuns
import PolygonDissection.CellEdgeGraph

/-! A locally straight part of the boundary cannot turn back on itself.
The direction law is derived from the original exact subdivision, not
from a classified kernel, angle type, or additional dissection premise. -/
namespace PolygonDissection.LeafStraightRuns
open Set ProblemStatement ProblemNormalization LeafRigidCorners LeafRawBridge
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph
noncomputable section

/-- A ray contained in the boundary has a sufficiently short initial
part in every open neighborhood of its base. -/
theorem short_ray (p a : Plane) (U : Set Plane) (hU : IsOpen U) (hp : p ∈ U) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ edgePoint p a t ∈ U := by
  have hc : Continuous (edgePoint p a) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have ho := hU.preimage hc
  have hz : (0 : ℝ) ∈ edgePoint p a ⁻¹' U := by
    change edgePoint p a 0 ∈ U
    simpa [edgePoint] using hp
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  let t := min ε 1 / 2
  have ht : 0 < t := half_pos (lt_min hε zero_lt_one)
  have hte : t < ε := by
    have h := min_le_left ε (1 : ℝ)
    dsimp [t] at *
    linarith
  have ht1 : t < 1 := by
    have h := min_le_right ε (1 : ℝ)
    dsimp [t] at *
    linarith
  refine ⟨t,ht,ht1,hball ?_⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using hte

/-- Every incident boundary segment at a locally straight point has
its direction in the line of the local straightness witness. -/
theorem ray_on_local_line (P : Set Plane) (p a c d : Plane)
    (U : Set Plane) (hU : IsOpen U) (hpU : p ∈ U)
    (r : ℝ) (hp : p = edgePoint c d r)
    (hlocal : frontier P ∩ U = segment ℝ c d ∩ U)
    (ha : edgeSet p a ⊆ frontier P) :
    ∃ k : ℝ, a.1-p.1 = k*(d.1-c.1) ∧ a.2-p.2 = k*(d.2-c.2) := by
  obtain ⟨t,ht,ht1,htU⟩ := short_ray p a U hU hpU
  have hx : edgePoint p a t ∈ frontier P ∩ U :=
    ⟨ha ⟨t,⟨ht.le,ht1.le⟩,rfl⟩,htU⟩
  rw [hlocal,← SimplePolygonLocal.edgeSet_eq_segment] at hx
  obtain ⟨u,_,he⟩ := hx.1
  have hp1 := congrArg Prod.fst hp
  have hp2 := congrArg Prod.snd hp
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  dsimp [edgePoint] at hp1 hp2 he1 he2
  refine ⟨(u-r)/t,?_,?_⟩
  · field_simp [ne_of_gt ht]
    nlinarith only [hp1,he1]
  · field_simp [ne_of_gt ht]
    nlinarith only [hp2,he2]

/-- Two nondegenerate rays in a locally straight frontier, with
disjoint relative interiors, necessarily point in opposite directions. -/
theorem straight_no_backtrack (P : Set Plane) (a p b : Plane)
    (ha : a ≠ p) (hb : b ≠ p) (hflat : locallyStraight P p)
    (hpa : edgeSet p a ⊆ frontier P) (hpb : edgeSet p b ⊆ frontier P)
    (hdis : ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
      edgePoint p a t ≠ edgePoint p b u) :
    ∃ k : ℝ, 0 < k ∧
      b.1-p.1 = k*(p.1-a.1) ∧ b.2-p.2 = k*(p.2-a.2) := by
  obtain ⟨U,hU,hpU,c,d,_,⟨r,_,_,hr⟩,hlocal⟩ := hflat
  rw [mix_eq_edgePoint] at hr
  obtain ⟨x,hx1,hx2⟩ := ray_on_local_line P p a c d U hU hpU r hr hlocal hpa
  obtain ⟨y,hy1,hy2⟩ := ray_on_local_line P p b c d U hU hpU r hr hlocal hpb
  have hx : x ≠ 0 := by
    intro h
    apply ha
    rw [h] at hx1 hx2
    apply Prod.ext <;> linarith
  have hy : y ≠ 0 := by
    intro h
    apply hb
    rw [h] at hy1 hy2
    apply Prod.ext <;> linarith
  let q := y/x
  have hq : q ≠ 0 := div_ne_zero hy hx
  have h1 : b.1-p.1 = q*(a.1-p.1) := by
    rw [hy1,hx1]
    dsimp [q]
    field_simp [hx] <;> ring
  have h2 : b.2-p.2 = q*(a.2-p.2) := by
    rw [hy2,hx2]
    dsimp [q]
    field_simp [hx] <;> ring
  have hneg : q < 0 := by
    by_contra hn
    have hpos : 0 < q := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hq)
    let t := min 1 q / 2
    have ht : 0 < t := half_pos (lt_min zero_lt_one hpos)
    have ht1 : t < 1 := by
      have h := min_le_left (1 : ℝ) q
      dsimp [t] at *
      linarith
    have htq : t < q := by
      have h := min_le_right (1 : ℝ) q
      dsimp [t] at *
      linarith
    have hu : 0 < t/q := div_pos ht hpos
    have hu1 : t/q < 1 := (div_lt_one hpos).mpr htq
    apply hdis t (t/q) ht ht1 hu hu1
    apply Prod.ext
    · change p.1+t*(a.1-p.1) = p.1+(t/q)*(b.1-p.1)
      rw [h1]
      field_simp [hq] <;> ring
    · change p.2+t*(a.2-p.2) = p.2+(t/q)*(b.2-p.2)
      rw [h2]
      field_simp [hq] <;> ring
  refine ⟨-q,neg_pos.mpr hneg,?_,?_⟩
  · rw [h1]
    ring
  · rw [h2]
    ring

section Actual
variable {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
variable (D : Data n v s Q)

/-- A nontrue junction in the actual directed face has a positive
forward displacement ratio. A flat point may be a global branch. -/
theorem raw_flat_forward (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (e : Occurrence n s) (hf : ¬ trueCorner (Q e.1) (D.finish e)) :
    ∃ k : ℝ, 0 < k ∧
      (D.finish (D.phi e)).1-(D.finish e).1 = k*((D.finish e).1-(D.start e).1) ∧
      (D.finish (D.phi e)).2-(D.finish e).2 = k*((D.finish e).2-(D.start e).2) := by
  let a := D.start e
  let p := D.finish e
  let b := D.finish (D.phi e)
  have hpa : edgeSet p a = occurrenceSet v s e := by
    rw [occurrence_support D e]
    dsimp [p,a]
    rw [SimplePolygonLocal.edgeSet_eq_segment,SimplePolygonLocal.edgeSet_eq_segment,segment_symm]
  have hpb : edgeSet p b = occurrenceSet v s (D.phi e) := by
    rw [occurrence_support D (D.phi e),D.phi_endpoint]
  have ha : a ≠ p := D.nondegenerate e.1 e.2
  have hbne : b ≠ p := by
    intro h
    exact D.nondegenerate (D.phi e).1 (D.phi e).2
      ((D.phi_endpoint e).trans h.symm)
  have hp : p ∈ frontier (Q e.1) := by
    apply cell_boundary V hb hex e
    rw [← hpa]
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [edgePoint]⟩
  have hflat : locallyStraight (Q e.1) p := by
    by_contra hh
    exact hf ⟨hp,hh⟩
  apply straight_no_backtrack (Q e.1) a p b ha hbne hflat
  · rw [hpa]
    exact cell_boundary V hb hex e
  · rw [hpb]
    exact cell_boundary V hb hex (D.phi e)
  · intro t u ht ht1 hu hu1 he
    let z := edgePoint p b u
    have hzB : z ∈ occurrenceSet v s (D.phi e) := by
      rw [← hpb]
      exact ⟨u,⟨hu.le,hu1.le⟩,rfl⟩
    have hzA : z ∈ occurrenceSet v s e := by
      rw [← hpa]
      exact ⟨t,⟨ht.le,ht1.le⟩,he⟩
    have hzV : z ∉ V := by
      intro hz
      have hh : z ∈ occurrenceSet v s (D.phi e) ∩ (V : Set Plane) := ⟨hzB,hz⟩
      rw [cell_endpoints D V hex (D.phi e),D.phi_endpoint] at hh
      rcases mem_insert_iff.mp hh with h | h
      · have h0 : u = 0 := edgePoint_injective p b hbne.symm
          (by simpa [z,p,edgePoint] using h)
        linarith
      · have h1 : u = 1 := edgePoint_injective p b hbne.symm
          (by simpa [z,b,edgePoint] using mem_singleton_iff.mp h)
        linarith
    have heq := same_owner_eq V hn hv hs hex hvmem e (D.phi e) rfl z hzV hzA hzB
    exact ha (by
      have hh := D.phi_endpoint e
      rw [← heq] at hh
      exact hh)

end Actual
end
end PolygonDissection.LeafStraightRuns
