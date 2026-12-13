import PolygonDissection.CellKernelIntervals
import PolygonDissection.CellKernelPorts

/-! Draft: supply the retained predicate and target corner membership from
the original boundary witness, with no minimal raw polygon representation. -/
open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelMarking
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelRetained CellKernelIntervals

noncomputable section

/-- A geometric extreme point of the closed target cannot occur only in
the interior of a raw edge. The hypothesis is intended for the actual
three or four standard target corners, not an extra dissection premise. -/
def StrictExtreme (X : Set Plane) (p : Plane) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ t : ℝ, 0 < t → t < 1 →
    edgePoint a b t = p → a = p

theorem extreme_is_raw_vertex {n : ℕ} (X : Set Plane) (v : Fin n → Plane)
    (hc : IsClosed X)
    (hb : frontier X = ⋃ k, ProblemStatement.edge v k)
    (p : Plane) (hp : p ∈ frontier X) (he : StrictExtreme X p) :
    ∃ k, v k = p := by
  rw [hb] at hp
  obtain ⟨k,hk⟩ := mem_iUnion.mp hp
  have hend (j : Fin n) : v j ∈ X := by
    have hf : v j ∈ frontier X := by
      rw [hb]
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
      exact left_endpoint_mem _ _
    rw [hc.frontier_eq] at hf
    exact hf.1
  rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] at hk
  obtain ⟨t,ht,hp⟩ := hk
  by_cases h0 : t = 0
  · subst t
    exact ⟨k,by simpa [edgePoint] using hp⟩
  · by_cases h1 : t = 1
    · subst t
      exact ⟨ProblemStatement.next k,by simpa [edgePoint] using hp⟩
    · exact ⟨k,he _ (hend k) _ (hend (ProblemStatement.next k)) t
        (lt_of_le_of_ne ht.1 (Ne.symm h0)) (lt_of_le_of_ne ht.2 h1) hp⟩

/-- An endpoint of a closed real interval cannot be a strict mixture of
two distinct points of that interval. -/
theorem scalar_extreme (s a b p t : ℝ)
    (ha : 0 ≤ a ∧ a ≤ s) (hb : 0 ≤ b ∧ b ≤ s)
    (hp : p = 0 ∨ p = s) (ht : 0 < t ∧ t < 1)
    (hm : a + t*(b-a) = p) : a = p := by
  have hu : 0 < 1-t := by linarith [ht.2]
  rcases hp with h|h
  · rw [h] at hm ⊢
    by_contra hn
    have hap : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hn)
    nlinarith [mul_pos hu hap,mul_nonneg ht.1.le hb.1]
  · rw [h] at hm ⊢
    by_contra hn
    have hap : 0 < s-a := sub_pos.mpr (lt_of_le_of_ne ha.2 hn)
    nlinarith [mul_pos hu hap,mul_nonneg ht.1.le (sub_nonneg.mpr hb.2)]

theorem square_extreme (s : ℝ) (p : Plane)
    (hx : p.1 = 0 ∨ p.1 = s) (hy : p.2 = 0 ∨ p.2 = s) :
    StrictExtreme (ProblemStatement.square s) p := by
  intro a ha b hb t ht0 ht1 hm
  change 0 ≤ a.1 ∧ a.1 ≤ s ∧ 0 ≤ a.2 ∧ a.2 ≤ s at ha
  change 0 ≤ b.1 ∧ b.1 ≤ s ∧ 0 ≤ b.2 ∧ b.2 ≤ s at hb
  apply Prod.ext
  · exact scalar_extreme s a.1 b.1 p.1 t ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ hx
      ⟨ht0,ht1⟩ (congrArg Prod.fst hm)
  · exact scalar_extreme s a.2 b.2 p.2 t ha.2.2 hb.2.2 hy
      ⟨ht0,ht1⟩ (congrArg Prod.snd hm)

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

variable (D : Data n v s Q)

/-- Use true target corners and branching vertices only. In particular,
do not retain arbitrary flat vertices of the chosen boundary witness. -/
def keep (corners : Finset Plane) (p : Plane) : Prop :=
  p ∈ corners ∨ 3 ≤ degree D p

theorem keep_degree_two (corners : Finset Plane) (d : Occurrence n s)
    (h : ¬ keep D corners (D.start d)) : degree D (D.start d) = 2 := by
  have hlo := degree_ge_two D (D.start d) d rfl
  have hhi : ¬ 3 ≤ degree D (D.start d) := fun hh => h (Or.inr hh)
  omega

/-- Any retained corner in the exact raw vertex set suffices for all
faces to have a nonempty retained interval decomposition. -/
theorem keep_hits (corners V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hrange : Set.range D.start = (V : Set Plane))
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (hc : ∃ p ∈ corners, p ∈ V) :
    ∀ i, ∃ b : FaceCell (s i), keep D corners (D.start ⟨i,b⟩) := by
  obtain ⟨p,hpc,hpv⟩ := hc
  have hmem : p ∈ Set.range D.start := by rw [hrange]; exact hpv
  obtain ⟨r,hr⟩ := hmem
  have hkeep : keep D corners (D.start r) := Or.inl (by rwa [hr])
  intro i
  obtain ⟨a⟩ := face_nonempty D V hn hb hex hvmem i
  exact every_face_hits D (keep D corners) (keep_degree_two D corners) hreach r hkeep i a

end

end PolygonDissection.CellKernelMarking
