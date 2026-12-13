import PolygonDissection.LeafStraightRuns

/-! The first retained true-corner run is an intrinsic true edge.
Every step is on the same original raw face. Positive displacement
and the absence of intermediate true corners are proved together. -/
namespace PolygonDissection.LeafTrueRunSegments
open Set ProblemStatement LeafRigidCorners LeafRawBridge LeafTrueEdges
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellKernelIntervals
open LeafCornerOccurrences LeafTrueRuns LeafStraightRuns
noncomputable section

/-- Positive continuation gives an exact covering of the long chord
by the two constituent segments (only this inclusion is needed). -/
theorem positive_join_cover (a p b : Plane) (k : ℝ) (hk : 0 < k)
    (hx : b.1-p.1 = k*(p.1-a.1))
    (hy : b.2-p.2 = k*(p.2-a.2)) :
    edgeSet a b ⊆ edgeSet a p ∪ edgeSet p b := by
  have hx' : b.1-a.1 = (1+k)*(p.1-a.1) := by
    calc
      b.1-a.1 = (b.1-p.1)+(p.1-a.1) := by ring
      _ = _ := by rw [hx]; ring
  have hy' : b.2-a.2 = (1+k)*(p.2-a.2) := by
    calc
      b.2-a.2 = (b.2-p.2)+(p.2-a.2) := by ring
      _ = _ := by rw [hy]; ring
  rintro z ⟨t,ht,rfl⟩
  let u := (1+k)*t
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) ht.1
  have huk : u ≤ 1+k := by
    dsimp [u]
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr ht.2)]
  by_cases hu : u ≤ 1
  · left
    refine ⟨u,⟨hu0,hu⟩,?_⟩
    apply Prod.ext
    · change a.1+u*(p.1-a.1) = a.1+t*(b.1-a.1)
      rw [hx']
      dsimp [u]
      ring
    · change a.2+u*(p.2-a.2) = a.2+t*(b.2-a.2)
      rw [hy']
      dsimp [u]
      ring
  · right
    have hq0 : 0 ≤ (u-1)/k := div_nonneg (by linarith) hk.le
    have hq1 : (u-1)/k ≤ 1 := (div_le_one hk).mpr (by linarith)
    refine ⟨(u-1)/k,⟨hq0,hq1⟩,?_⟩
    apply Prod.ext
    · change p.1+(u-1)/k*(b.1-p.1) = a.1+t*(b.1-a.1)
      rw [hx,hx']
      dsimp [u]
      field_simp [ne_of_gt hk] <;> ring
    · change p.2+(u-1)/k*(b.2-p.2) = a.2+t*(b.2-a.2)
      rw [hy,hy']
      dsimp [u]
      field_simp [ne_of_gt hk] <;> ring

section Actual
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
theorem raw_trueCorner_endpoint (a : Occurrence n s) (p : Plane)
    (hp : p ∈ edgeSet (D.start a) (D.finish a))
    (hc : trueCorner (Q a.1) p) :
    p = D.start a ∨ p = D.finish a := by
  obtain ⟨k,hk⟩ := trueCorner_is_raw_vertex (Q a.1) (v a.1)
    (hn a.1) (hv a.1) (hb a.1) (hs a.1) p hc
  have hpV : p ∈ V := hk ▸ hvmem a.1 k
  have hmem : p ∈ occurrenceSet v s a ∩ (V : Set Plane) :=
    ⟨(occurrence_support D a).symm ▸ hp,hpV⟩
  rw [cell_endpoints D V hex a] at hmem
  simpa only [mem_insert_iff,mem_singleton_iff] using hmem

include hn hv hb hs hex hvmem in
/-- Strong induction invariant on the existing raw face block:
the displacement is a positive multiple of the first cell, the
chord is contained in the frontier, and true corners can occur only
at its endpoints. No retained-kernel degree condition is used. -/

theorem trueRun_chord (i : I) {a l : Occurrence n s} {m : ℕ}
    (h : Run D (trueCorner (Q i)) a l m) (ho : a.1 = i) :
    ∃ c : ℝ, 0 < c ∧
      (D.finish l).1-(D.start a).1 = c*((D.finish a).1-(D.start a).1) ∧
      (D.finish l).2-(D.start a).2 = c*((D.finish a).2-(D.start a).2) ∧
      edgeSet (D.start a) (D.finish l) ⊆ frontier (Q i) ∧
      ∀ p ∈ edgeSet (D.start a) (D.finish l), trueCorner (Q i) p →
        p = D.start a ∨ p = D.finish l := by
  induction h with
  | single a =>
    refine ⟨1,zero_lt_one,by ring,by ring,?_,?_⟩
    · rw [← occurrence_support D a,← ho]
      exact cell_boundary V hb hex a
    · intro p hp hc
      exact raw_trueCorner_endpoint D V hn hv hb hs hex hvmem a p hp (ho.symm ▸ hc)
  | @step a l m hmid tail ih =>
    have ho' : (D.phi a).1 = i := ho
    obtain ⟨c,hc,hx,hy,hsub,hend⟩ := ih ho'
    rw [D.phi_endpoint] at hx hy hsub hend
    have hf : ¬ trueCorner (Q a.1) (D.finish a) := by
      rw [ho]
      exact hmid
    obtain ⟨r,hr,hx',hy'⟩ := raw_flat_forward D V hn hv hb hs hex hvmem a hf
    have Hx : (D.finish l).1-(D.finish a).1 =
        (c*r)*((D.finish a).1-(D.start a).1) := by
      rw [hx,hx']
      ring
    have Hy : (D.finish l).2-(D.finish a).2 =
        (c*r)*((D.finish a).2-(D.start a).2) := by
      rw [hy,hy']
      ring
    have hcover := positive_join_cover (D.start a) (D.finish a) (D.finish l)
      (c*r) (mul_pos hc hr) Hx Hy
    refine ⟨1+c*r,by linarith [mul_pos hc hr],?_,?_,?_,?_⟩
    · calc
        (D.finish l).1-(D.start a).1 =
          ((D.finish l).1-(D.finish a).1)+((D.finish a).1-(D.start a).1) := by ring
        _ = _ := by rw [Hx]; ring
    · calc
        (D.finish l).2-(D.start a).2 =
          ((D.finish l).2-(D.finish a).2)+((D.finish a).2-(D.start a).2) := by ring
        _ = _ := by rw [Hy]; ring
    · intro p hp
      rcases hcover hp with hp' | hp'
      · rw [← occurrence_support D a] at hp'
        rw [← ho]
        exact cell_boundary V hb hex a hp'
      · exact hsub hp'
    · intro p hp htrue
      rcases hcover hp with hp' | hp'
      · rcases raw_trueCorner_endpoint D V hn hv hb hs hex hvmem a p hp'
          (ho.symm ▸ htrue) with he | he
        · exact Or.inl he
        · exact False.elim (hmid (he ▸ htrue))
      · rcases hend p hp' htrue with he | he
        · exact False.elim (hmid (he ▸ htrue))
        · exact Or.inr he

include hn hv hb hs hex hvmem in
/-- Nonreturn also holds when either endpoint is flat for its owner. -/
theorem trueRun_nonreturn {a l : Occurrence n s} {k : ℕ}
    (h : Run D (trueCorner (Q a.1)) a l k) : D.start a ≠ D.finish l := by
  obtain ⟨c,hc,hx,hy,_,_⟩ := trueRun_chord D V hn hv hb hs hex hvmem a.1 h rfl
  intro he
  rw [← he, sub_self] at hx hy
  have hx0 := sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left (ne_of_gt hc))
  have hy0 := sub_eq_zero.mp ((mul_eq_zero.mp hy.symm).resolve_left (ne_of_gt hc))
  exact D.nondegenerate a.1 a.2 (Prod.ext hx0.symm hy0.symm)

include hn hv hb hs hex hvmem in
theorem nextTrue_edge (a : Corner D) :
    trueEdge (Q a.val.1) (D.start a.val) (D.start (nextTrue D a).val) := by
  rw [nextTrue_point]
  obtain ⟨c,hc,hx,hy,hsub,hend⟩ :=
    trueRun_chord D V hn hv hb hs hex hvmem a.val.1 (trueRun_spec D a).1 rfl
  refine ⟨?_,a.property,(trueRun_spec D a).2,?_,?_⟩
  · intro h
    have hx0 : (D.finish a.val).1 = (D.start a.val).1 := by
      have h0 : c*((D.finish a.val).1-(D.start a.val).1) = 0 := by
        rw [← hx,← h]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hc))
    have hy0 : (D.finish a.val).2 = (D.start a.val).2 := by
      have h0 : c*((D.finish a.val).2-(D.start a.val).2) = 0 := by
        rw [← hy,← h]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hc))
    exact D.nondegenerate a.val.1 a.val.2 (Prod.ext hx0.symm hy0.symm)
  · rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact hsub
  · rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact hend

end Actual
end
end PolygonDissection.LeafTrueRunSegments

#print axioms PolygonDissection.LeafTrueRunSegments.trueRun_nonreturn
