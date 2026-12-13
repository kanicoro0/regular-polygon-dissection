import PolygonDissection.CellIncidence
import PolygonDissection.RayParityPlane
import PolygonDissection.ReducedIncidence

/-! Actual undirected cells, selected by one nonvertical shear.
No quotient, extra orientation choice, or additional geometric hypothesis
is used by `dissection_edge_graph`. -/

open Set
namespace PolygonDissection.CellEdgeGraph
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence RayParityPlane
noncomputable section

variable {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

theorem edgePoint_interpolate (a b : Plane) (l u t : ℝ) :
    edgePoint (edgePoint a b l) (edgePoint a b u) t =
      edgePoint a b (l + (u-l)*t) := by
  ext <;> simp only [edgePoint] <;> ring

theorem cell_support (a b : Plane) {T : Finset ℝ} (d : ParamCell T) :
    cellSet a b d = edgeSet (edgePoint a b (lower d)) (edgePoint a b (upper d)) := by
  have hpos : 0 < upper d - lower d := sub_pos.mpr d.property.1
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨(t-lower d)/(upper d-lower d),⟨?_,?_⟩,?_⟩
    · exact div_nonneg (sub_nonneg.mpr ht.1) hpos.le
    · apply (div_le_one hpos).mpr
      linarith [ht.2]
    · rw [edgePoint_interpolate]
      congr 1
      field_simp [ne_of_gt hpos]
  · rintro ⟨t,ht,rfl⟩
    rw [edgePoint_interpolate]
    refine ⟨lower d + (upper d-lower d)*t,⟨?_,?_⟩,rfl⟩
    · nlinarith [mul_nonneg hpos.le ht.1]
    · nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr ht.2)]

theorem occurrence_support (D : Data n v s Q) (d : Occurrence n s) :
    occurrenceSet v s d = edgeSet (D.start d) (D.finish d) := by
  have h := cell_support (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) d.2.2
  change cellSet _ _ _ = _
  rw [h]
  cases hb : D.forward d.1 <;>
    simp only [Data.start,Data.finish,directedStart,directedEnd,hb,Bool.false_eq_true,
      if_false,if_true,startPoint,keyPoint,startKey,endPoint]
  rw [SimplePolygonLocal.edgeSet_eq_segment,SimplePolygonLocal.edgeSet_eq_segment,
    segment_symm]

/-- At a nonvertex point, the original simple boundary and exact raw
subdivision determine a unique occurrence of any fixed owner. -/
theorem same_owner_eq (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (a b : Occurrence n s) (hown : a.1 = b.1)
    (p : Plane) (hp : p ∉ V)
    (ha : p ∈ occurrenceSet v s a) (hb : p ∈ occurrenceSet v s b) : a = b := by
  rcases a with ⟨i,k,a⟩
  rcases b with ⟨j,l,b⟩
  change i = j at hown
  subst j
  have hraw (k : Fin (n i)) (d : ParamCell (s i k))
      (hd : p ∈ cellSet (v i k) (v i (ProblemStatement.next k)) d) :
      p ∈ ProblemStatement.edge (v i) k := by
    rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
    exact cell_subset_edge V _ _ _ (hex i k) d hd
  have hkl : k = l := by
    by_contra he
    rcases (hs i k l he p ⟨hraw k a ha,hraw l b hb⟩).1 with h | h
    · exact hp (h ▸ hvmem i k)
    · exact hp (h ▸ hvmem i (ProblemStatement.next k))
  subst l
  have hne : v i k ≠ v i (ProblemStatement.next k) :=
    fun h => SimplePolygonLocal.next_ne_self (hn i) k ((hv i h).symm)
  obtain ⟨d,_,hd⟩ := unique_cell_on_raw V _ _ hne (s i k) (hex i k)
    (hvmem i k) (hvmem i (ProblemStatement.next k)) p
    (cell_subset_edge V _ _ _ (hex i k) a ha) hp
  have he : a = b := (hd a ha).trans (hd b hb).symm
  subst b
  rfl

theorem twin_start (D : Data n v s Q) (d : Occurrence n s) :
    D.start (D.twin d) = D.finish d := (D.twin_reverse d).1

theorem twin_finish (D : Data n v s Q) (d : Occurrence n s) :
    D.finish (D.twin d) = D.start d := (D.twin_reverse d).2

abbrev Edge (D : Data n v s Q) (c : ℝ) :=
  {d : Occurrence n s // shearX c (D.start d) < shearX c (D.finish d)}

variable (D : Data n v s Q) (c : ℝ)
  (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d))

theorem midpoint_off_vertices (V : Finset Plane)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) : edgePoint (D.start d) (D.finish d) (1/2) ∉ V := by
  let p := edgePoint (D.start d) (D.finish d) (1/2)
  have hmem : p ∈ occurrenceSet v s d := by
    rw [occurrence_support]
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  intro hp
  have h : p ∈ occurrenceSet v s d ∩ (V : Set Plane) := ⟨hmem,hp⟩
  rw [cell_endpoints D V hex d] at h
  have hinj := edgePoint_injective _ _ (D.nondegenerate d.1 d.2)
  rcases mem_insert_iff.mp h with h | h
  · have ht : (1/2 : ℝ) = 0 := hinj (by simpa [edgePoint,p] using h)
    norm_num at ht
  · have ht : (1/2 : ℝ) = 1 := hinj (by
      simpa [edgePoint,p] using mem_singleton_iff.mp h)
    norm_num at ht

/-- Pointwise ownership and per-owner uniqueness identify the two
occurrences through every nonvertex point. No segment intersection
classification or further noncrossing premise is needed. -/
theorem meeting_eq (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) (hc : ∀ i, IsClosed (Q i))
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (a b : Occurrence n s) (p : Plane) (hp : p ∉ V)
    (ha : p ∈ occurrenceSet v s a) (hb' : p ∈ occurrenceSet v s b) :
    b = a ∨ b = D.twin a := by
  have hmem (d : Occurrence n s) (hd : p ∈ occurrenceSet v s d) : p ∈ Q d.1 := by
    have h := cell_boundary V hb hex d hd
    rw [(hc d.1).frontier_eq] at h
    exact h.1
  have ht : p ∈ occurrenceSet v s (D.twin a) := (D.twin_cell a).symm ▸ ha
  rcases htwo p hp a.1 (D.twin a).1 b.1 (D.twin_other a).symm
      (hmem a ha) (hmem (D.twin a) ht) (hmem b hb') with he | he
  · exact Or.inl (same_owner_eq V hn hv hs hex hvmem b a he p hp hb' ha)
  · exact Or.inr (same_owner_eq V hn hv hs hex hvmem b (D.twin a) he p hp hb' ht)

theorem midpoint_off_other (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) (hc : ∀ i, IsClosed (Q i))
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (e f : Edge D c) (hne : f ≠ e) :
    edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
      edgeSet (D.start f.val) (D.finish f.val) := by
  let p := edgePoint (D.start e.val) (D.finish e.val) (1/2)
  have he : p ∈ occurrenceSet v s e.val := by
    rw [occurrence_support]
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  intro hf
  rw [← occurrence_support] at hf
  rcases meeting_eq D V hn hv hb hs hex hvmem hc htwo e.val f.val p
      (midpoint_off_vertices D V hex e.val) he hf with h | h
  · exact hne (Subtype.ext h)
  · have hpos := f.property
    rw [h,twin_start D e.val,twin_finish D e.val] at hpos
    exact (not_lt_of_gt e.property) hpos

def rep (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d)) (d : Occurrence n s) : Edge D c := by
  classical
  by_cases h : shearX c (D.start d) < shearX c (D.finish d)
  · exact ⟨d,h⟩
  · exact ⟨D.twin d, by
      rw [twin_start D d,twin_finish D d]
      exact lt_of_le_of_ne (le_of_not_gt h) (hnv d).symm⟩

theorem rep_positive (e : Edge D c) : rep D c hnv e.val = e := by
  apply Subtype.ext
  simp [rep,e.property]

theorem rep_twin (d : Occurrence n s) :
    rep D c hnv (D.twin d) = rep D c hnv d := by
  apply Subtype.ext
  have hrev : D.start (D.twin d) = D.finish d ∧ D.finish (D.twin d) = D.start d := D.twin_reverse d
  by_cases h : shearX c (D.start d) < shearX c (D.finish d)
  · have ht : ¬ shearX c (D.start (D.twin d)) < shearX c (D.finish (D.twin d)) := by
      rw [hrev.1,hrev.2]
      exact not_lt_of_gt h
    simp [rep,h,ht,D.twin_involutive d]
  · have ht : shearX c (D.start (D.twin d)) < shearX c (D.finish (D.twin d)) := by
      rw [hrev.1,hrev.2]
      exact lt_of_le_of_ne (le_of_not_gt h) (hnv d).symm
    simp [rep,h,ht]

/-- Exactly two darts per selected edge, with the original twin as reversal. -/
def dartEquiv (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d)) : Edge D c × Bool ≃ Occurrence n s where
  toFun p := if p.2 then D.twin p.1.val else p.1.val
  invFun d := (rep D c hnv d, decide (¬ shearX c (D.start d) < shearX c (D.finish d)))
  left_inv := by
    rintro ⟨e,b⟩
    cases b
    · simp [rep,e.property]
    · have ht : ¬ shearX c (D.start (D.twin e.val)) <
          shearX c (D.finish (D.twin e.val)) := by
        rw [twin_start D e.val,twin_finish D e.val]
        exact not_lt_of_gt e.property
      simp [ht,rep_twin,rep_positive]
  right_inv := by
    intro d
    by_cases h : shearX c (D.start d) < shearX c (D.finish d)
    · simp [rep,h]
    · simp [rep,h,D.twin_involutive d]

variable (V : Finset Plane)
  (hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V)

def source (e : Edge D c) : ↥V := ⟨D.start e.val,(hends e.val).1⟩
def target (e : Edge D c) : ↥V := ⟨D.finish e.val,(hends e.val).2⟩

include hnv in
theorem step_adj (d : Occurrence n s) :
    ReducedIncidence.Adj (source D c V hends) (target D c V hends)
      ⟨D.start d,(hends d).1⟩ ⟨D.finish d,(hends d).2⟩ := by
  refine ⟨rep D c hnv d,?_⟩
  by_cases h : shearX c (D.start d) < shearX c (D.finish d)
  · left
    constructor <;> apply Subtype.ext <;> simp [source,target,rep,h]
  · right
    constructor <;> apply Subtype.ext
    · simpa [source,rep,h] using (D.twin_reverse d).1
    · simpa [target,rep,h] using (D.twin_reverse d).2

include hnv in
/-- Lift the checked whole-plane connectivity to the actual finite vertices. -/
theorem connected
    (hrange : Set.range D.start = (V : Set Plane))
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b)) (a b : ↥V) :
    Relation.ReflTransGen
      (ReducedIncidence.Adj (source D c V hends) (target D c V hends)) a b := by
  have lift (p q : Plane) (hp : p ∈ V) (hq : q ∈ V)
      (h : Relation.ReflTransGen
        (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q) p q) :
      Relation.ReflTransGen
        (ReducedIncidence.Adj (source D c V hends) (target D c V hends))
        ⟨p,hp⟩ ⟨q,hq⟩ := by
    induction h with
    | refl => exact .refl
    | @tail q z _ hz ih =>
      obtain ⟨d,hd,hz⟩ := hz
      have hq' : q ∈ V := hd ▸ (hends d).1
      have hs := step_adj D c hnv V hends d
      have he : ReducedIncidence.Adj (source D c V hends) (target D c V hends)
          ⟨q,hq'⟩ ⟨z,hq⟩ := by simpa only [hd,hz] using hs
      exact (ih hq').tail he
  obtain ⟨d,hd⟩ := (hrange.symm ▸ a.property : a.val ∈ Set.range D.start)
  obtain ⟨e,he⟩ := (hrange.symm ▸ b.property : b.val ∈ Set.range D.start)
  exact lift a.val b.val a.property b.property (hd ▸ he ▸ hreach d e)

/-- One theorem from the original simple dissection to ordered finite
edges and a connected finite graph, retaining the same directed witness. -/
theorem dissection_edge_graph {A : Type*} [Fintype A]
    (X : Set Plane) (P : A → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option A → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
    ∃ D : Data n v s (CommonEdgeOwners.withExterior X P), ∃ c : ℝ,
    ∃ V : Finset Plane, ∃ hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (CommonEdgeOwners.withExterior X P i) =
        ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V) ∧
      (∀ i k, v i k ∈ V) ∧
      (∀ d, shearX c (D.start d) ≠ shearX c (D.finish d)) ∧
      Set.range D.start = (V : Set Plane) ∧
      (∀ a b, D.start a = D.start b → ∃ m : ℕ,
        ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b) ∧
      (∀ a b, Relation.ReflTransGen
        (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
        (D.start a) (D.start b)) ∧
      (∀ e f : Edge D c, f ≠ e →
        edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
          edgeSet (D.start f.val) (D.finish f.val)) ∧
      (∀ a b, Relation.ReflTransGen
        (ReducedIncidence.Adj (source D c V hends) (target D c V hends)) a b) := by
  classical
  obtain ⟨n,v,s,hn,hv,hb,hs,hex,D,hrange,hrot,hreach⟩ :=
    dissection_connected X P hX hP hcover hdis
  letI : Fintype (Occurrence n s) := Fintype.ofFinite _
  obtain ⟨c,hnv⟩ := exists_nonvertical D.start D.finish (fun d => D.nondegenerate d.1 d.2)
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hends (d : Occurrence n s) : D.start d ∈ V ∧ D.finish d ∈ V :=
    ⟨(endpoint_membership D V hex d).1.2,(endpoint_membership D V hex d).2.2⟩
  have hvmem (i : Option A) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨hc,_,_,_⟩ := CommonEdgeOwners.withExterior_data X P hX hP hcover hdis
  have htwo := original_at_most_two X P hX hP hcover hdis n v hn hv hb hs
  exact ⟨n,v,s,D,c,V,hends,hn,hv,hb,hs,hex,hvmem,hnv,hrange,hrot,hreach,
    midpoint_off_other D c V hn hv hb hs hex hvmem hc htwo,
    connected D c hnv V hends hrange hreach⟩

end
end PolygonDissection.CellEdgeGraph
