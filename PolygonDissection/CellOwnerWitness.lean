import PolygonDissection.DissectionEdgeOwners
import PolygonDissection.FiniteClosedCover

open Set
namespace PolygonDissection.CellOwnerWitness
open LocalPolygonGeometry AffineSectorTransport CommonEdgeOwners CommonStraightChart
noncomputable section

/-- Keep the same boundary witnesses throughout, including their edge
intersection condition. Both actual and exterior boundaries have exactly
two boundary owners at every point outside the common raw vertex set.
The exterior is never assumed to be compact or a simple polygon. -/
theorem boundary_witness {I : Type*} [Fintype I]
    (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option I → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i p, (∀ j k, p ≠ v j k) → p ∈ frontier (withExterior X P i) →
        ∃ j k : Option I, j ≠ k ∧ ∀ l,
          p ∈ frontier (withExterior X P l) ↔ l = j ∨ l = k) := by
  classical
  let Q := withExterior X P
  have hext := exterior_data X hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed X hX)
  have hbnd (i : Option I) : ProblemStatement.SimpleBoundary (Q i) := by
    cases i with
    | none =>
      obtain ⟨n,hn,v,hv,hb,hs⟩ := hX.2.2
      exact ⟨n,hn,v,hv,hext.2.2.trans hb,hs⟩
    | some i => exact (hP i).2.2
  choose n hn v hv hb hs using hbnd
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  refine ⟨n,v,hn,hv,hb,hs,?_⟩
  intro i p hnov hp
  have hanchor : ∃ a : I, p ∈ frontier (P a) := by
    cases i with
    | some a => exact ⟨a,hp⟩
    | none =>
      change p ∈ frontier ((interior X)ᶜ) at hp
      rw [hext.2.2, hX.1.isClosed.frontier_eq] at hp
      have hpX : p ∈ ⋃ a, P a := hcover.symm ▸ hp.1
      obtain ⟨a,ha⟩ := mem_iUnion.mp hpX
      have hsub : P a ⊆ X := hcover ▸ subset_iUnion P a
      refine ⟨a,?_⟩
      rw [(hP a).1.isClosed.frontier_eq]
      exact ⟨ha,fun h => hp.2 (interior_mono hsub h)⟩
  obtain ⟨a,ha⟩ := hanchor
  obtain ⟨j,k,hjk,howners⟩ := raw_boundaries_exactly_two Q hc hreg hpair hall
    n hn v hv hb hs p hnov (some a) (hP a) ha
  have hj : p ∈ Q j := (howners j).mpr (Or.inl rfl)
  have hk : p ∈ Q k := (howners k).mpr (Or.inr rfl)
  have hf (b c : Option I) (hne : b ≠ c) (hpb : p ∈ Q b) (hpc : p ∈ Q c) :
      p ∈ frontier (Q b) := by
    have hd := (hpair (Ne.symm hne)).closure_left isOpen_interior
    rw [hreg c] at hd
    rw [(hc b).frontier_eq]
    exact ⟨hpb,fun hi => Set.disjoint_left.mp hd hpc hi⟩
  refine ⟨j,k,hjk,?_⟩
  intro l
  constructor
  · intro h
    apply (howners l).mp
    rw [(hc l).frontier_eq] at h
    exact h.1
  · intro h
    rcases h with h | h
    · rw [h]
      exact hf j k hjk hj hk
    · rw [h]
      exact hf k j (Ne.symm hjk) hk hj

/-- The raw boundary representation is unique at every point away from
its vertices. This is the first stage of the occurrence fiber. -/
theorem unique_raw_edge {n : ℕ} (v : Fin n → Plane) (B : Set Plane)
    (hb : B = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (p : Plane) (hp : p ∈ B) (hnov : ∀ k, p ≠ v k) :
    ∃! k, p ∈ ProblemStatement.edge v k := by
  rw [hb] at hp
  obtain ⟨k,hk⟩ := mem_iUnion.mp hp
  refine ⟨k,hk,?_⟩
  intro l hl
  by_contra hne
  rcases (hs l k hne p ⟨hl,hk⟩).1 with h | h
  · exact hnov l h
  · exact hnov (ProblemStatement.next l) h


/-- All-label exact subdivision data from the same vertex witness. -/
theorem all_exact_subdivisions {I : Type*} [Fintype I]
    (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i)) :
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
      ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        GeometricSubdivision.edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j))) := by
  classical
  let V : Finset Plane := Finset.univ.biUnion (fun j => Finset.univ.image (v j))
  have h (i : I) (k : Fin (n i)) :
      ∃ s : Finset ℝ, ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧
        GeometricSubdivision.edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V := by
    apply ExactEdgeSubdivision.plane_exact_parameters
    intro he
    exact SimplePolygonLocal.next_ne_self (hn i) k ((hv i he).symm)
  choose s hs using h
  exact ⟨s,hs⟩


/-- Both parameters are members of one finite set. The gap condition
forces the upper endpoint; no arbitrary second parameter is chosen. -/
abbrev ParamCell (s : Finset ℝ) :=
  {p : (↥s) × (↥s) // p.1.val < p.2.val ∧
    ∀ z ∈ s, ¬ (p.1.val < z ∧ z < p.2.val)}

def lower {s : Finset ℝ} (c : ParamCell s) : ℝ := c.val.1.val

def upper {s : Finset ℝ} (c : ParamCell s) : ℝ := c.val.2.val

def cellSet (a b : Plane) {s : Finset ℝ} (c : ParamCell s) : Set Plane :=
  GeometricSubdivision.edgePoint a b '' Icc (lower c) (upper c)

theorem edgePoint_injective (a b : Plane) (hab : a ≠ b) :
    Function.Injective (GeometricSubdivision.edgePoint a b) := by
  by_cases h : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h h2)
    exact (show Function.LeftInverse (fun p : Plane => (p.2-a.2)/(b.2-a.2))
      (GeometricSubdivision.edgePoint a b) from
      fun t => GeometricSubdivision.affine_parameter a.2 b.2 t h2).injective
  · exact (show Function.LeftInverse (fun p : Plane => (p.1-a.1)/(b.1-a.1))
      (GeometricSubdivision.edgePoint a b) from
      fun t => GeometricSubdivision.affine_parameter a.1 b.1 t h).injective

theorem cell_subset_edge (V : Finset Plane) (a b : Plane) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (c : ParamCell s) : cellSet a b c ⊆ edgeSet a b := by
  have hl := (hs (lower c)).mp c.val.1.property
  have hu := (hs (upper c)).mp c.val.2.property
  rintro p ⟨t,ht,rfl⟩
  exact ⟨t,⟨le_trans hl.1 ht.1,le_trans ht.2 hu.2.1⟩,rfl⟩

/-- Exact parameters imply that removing the common vertices removes
precisely the two endpoints. The description works on arbitrary raw edges. -/
theorem cell_off_vertices (V : Finset Plane) (a b : Plane) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (c : ParamCell s) :
    cellSet a b c \ (V : Set Plane) =
      GeometricSubdivision.edgePoint a b '' Ioo (lower c) (upper c) := by
  have hl := (hs (lower c)).mp c.val.1.property
  have hu := (hs (upper c)).mp c.val.2.property
  ext p
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    refine ⟨t,⟨?_,?_⟩,rfl⟩
    · exact lt_of_le_of_ne ht.1 (fun h => hn (h ▸ hl.2.2))
    · exact lt_of_le_of_ne ht.2 (fun h => hn (h.symm ▸ hu.2.2))
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩,?_⟩
    intro hv
    exact c.property.2 t ((hs t).mpr ⟨le_trans hl.1 ht.1.le,
      le_trans ht.2.le hu.2.1,hv⟩) ht

/-- All local topological hypotheses of the abstract pairing theorem
are supplied by the finite parameter cell, with no geometric matching. -/
theorem cell_topology (V : Finset Plane) (a b : Plane) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (c : ParamCell s) :
    IsClosed (cellSet a b c) ∧
      IsPreconnected (cellSet a b c \ (V : Set Plane)) ∧
      (cellSet a b c \ (V : Set Plane)).Nonempty ∧
      closure (cellSet a b c \ (V : Set Plane)) = cellSet a b c := by
  have hcont : Continuous (GeometricSubdivision.edgePoint a b) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hclosed : IsClosed (cellSet a b c) := (isCompact_Icc.image hcont).isClosed
  have hlt : lower c < upper c := c.property.1
  refine ⟨hclosed,?_,?_,?_⟩
  · rw [cell_off_vertices V a b s hs c]
    exact isPreconnected_Ioo.image _ hcont.continuousOn
  · rw [cell_off_vertices V a b s hs c]
    exact (nonempty_Ioo.mpr hlt).image _
  · rw [cell_off_vertices V a b s hs c]
    apply le_antisymm
    · apply closure_minimal _ hclosed
      rintro p ⟨t,ht,rfl⟩
      exact ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
    · rintro p ⟨t,ht,rfl⟩
      have ht' : t ∈ closure (Ioo (lower c) (upper c)) := by
        rw [closure_Ioo (ne_of_lt hlt)]
        exact ht
      exact hcont.continuousWithinAt.mem_closure_image ht'

/-- Within a single nondegenerate raw edge the closed cell containing
a nonvertex point is unique. Reuse the existing interval disjointness. -/
theorem unique_cell_on_raw (V : Finset Plane) (a b : Plane) (hab : a ≠ b)
    (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (ha : a ∈ V) (hb : b ∈ V) (p : Plane) (hp : p ∈ edgeSet a b)
    (hn : p ∉ V) : ∃! c : ParamCell s, p ∈ cellSet a b c := by
  have h0 : 0 ∈ s := (hs 0).mpr ⟨le_refl 0,zero_le_one,
    by simpa [GeometricSubdivision.edgePoint] using ha⟩
  have h1 : 1 ∈ s := (hs 1).mpr ⟨zero_le_one,le_refl 1,
    by simpa [GeometricSubdivision.edgePoint] using hb⟩
  obtain ⟨t,ht,rfl⟩ := hp
  obtain ⟨u,hu,w,hw,hut,htw,huw,hgap⟩ :=
    ExactEdgeSubdivision.closed_cell_cover s h0 h1 t ht.1 ht.2
  let c : ParamCell s := ⟨(⟨u,hu⟩,⟨w,hw⟩),huw,hgap⟩
  have hc : GeometricSubdivision.edgePoint a b t ∈ cellSet a b c :=
    ⟨t,⟨hut,htw⟩,rfl⟩
  have htopen (d : ParamCell s)
      (hd : GeometricSubdivision.edgePoint a b t ∈ cellSet a b d) :
      t ∈ Ioo (lower d) (upper d) := by
    have h : GeometricSubdivision.edgePoint a b t ∈ cellSet a b d \ (V : Set Plane) :=
      ⟨hd,hn⟩
    rw [cell_off_vertices V a b s hs d] at h
    obtain ⟨z,hz,he⟩ := h
    exact (edgePoint_injective a b hab he) ▸ hz
  refine ⟨c,hc,?_⟩
  intro d hd
  have hdc : (lower d,upper d) = (lower c,upper c) := by
    by_contra hne
    exact GeometricSubdivision.consecutive_interiors_disjoint s
      d.val.1.property d.val.2.property c.val.1.property c.val.2.property
      d.property.1 c.property.1 d.property.2 c.property.2 hne
      ⟨t,(htopen d hd).1,(htopen d hd).2,(htopen c hc).1,(htopen c hc).2⟩
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hdc)) (Subtype.ext (congrArg Prod.snd hdc))

/-- The lower parameter determines the cell; the pair representation
is only convenient for reusing the verified consecutive-cell lemma. -/
theorem lower_injective (s : Finset ℝ) :
    Function.Injective (lower : ParamCell s → ℝ) := by
  intro c d h
  have he : upper c = upper d := by
    rcases lt_trichotomy (upper c) (upper d) with hcd | he | hdc
    · exact False.elim (d.property.2 (upper c) c.val.2.property
        ⟨by
          change lower d < upper c
          rw [← h]
          exact c.property.1,hcd⟩)
    · exact he
    · exact False.elim (c.property.2 (upper d) d.val.2.property
        ⟨by
          change lower c < upper d
          rw [h]
          exact d.property.1,hdc⟩)
  apply Subtype.ext
  exact Prod.ext (Subtype.ext h) (Subtype.ext he)


/-- All cell occurrences retain their actual boundary and raw-edge indices. -/
abbrev Occurrence {I : Type*} (n : I → ℕ) (s : ∀ i, Fin (n i) → Finset ℝ) :=
  Σ i : I, Σ k : Fin (n i), ParamCell (s i k)

def occurrenceSet {I : Type*} {n : I → ℕ} (v : ∀ i, Fin (n i) → Plane)
    (s : ∀ i, Fin (n i) → Finset ℝ) (d : Occurrence n s) : Set Plane :=
  cellSet (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) d.2.2

/-- The original geometric hypotheses imply the unoriented twin on all
cell occurrences, including the exterior. Keep the actual boundary and
exact parameter witnesses for the subsequent face successor construction. -/
theorem dissection_cell_pairing {I : Type*} [Fintype I]
    (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option I → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        GeometricSubdivision.edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) ∧
      ∃ twin : Occurrence n s → Occurrence n s, Function.Involutive twin ∧
        ∀ d, twin d ≠ d ∧ occurrenceSet v s (twin d) = occurrenceSet v s d ∧
          (twin d).1 ≠ d.1 := by
  classical
  obtain ⟨n,v,hn,hv,hb,hs,howners⟩ := boundary_witness X P hX hP hcover hdis
  obtain ⟨s,hex⟩ := all_exact_subdivisions n v hn hv
  refine ⟨n,v,s,hn,hv,hb,hs,hex,?_⟩
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  let D := Occurrence n s
  let C : D → Set Plane := occurrenceSet v s
  let B : Option I → Set Plane := fun i => frontier (withExterior X P i)
  haveI : Finite D := by
    dsimp [D,Occurrence]
    infer_instance
  have hvmem (i : Option I) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  have hneq (i : Option I) (k : Fin (n i)) : v i k ≠ v i (ProblemStatement.next k) := by
    intro h
    exact SimplePolygonLocal.next_ne_self (hn i) k ((hv i h).symm)
  have hraw (d : D) (p : Plane) (hp : p ∈ C d) :
      p ∈ ProblemStatement.edge (v d.1) d.2.1 := by
    rw [ProblemStatement.edge, ← SimplePolygonLocal.edgeSet_eq_segment]
    exact cell_subset_edge V _ _ _ (hex d.1 d.2.1) d.2.2 hp
  have hmem (d : D) (p : Plane) (hp : p ∈ C d) : p ∈ B d.1 := by
    change p ∈ frontier (withExterior X P d.1)
    rw [hb d.1]
    exact mem_iUnion.mpr ⟨d.2.1,hraw d p hp⟩
  have htop (d : D) : IsClosed (C d) ∧
      IsPreconnected (C d \ (V : Set Plane)) ∧
      (C d \ (V : Set Plane)).Nonempty ∧
      closure (C d \ (V : Set Plane)) = C d :=
    cell_topology V _ _ _ (hex d.1 d.2.1) d.2.2
  have hfiber (i : Option I) (p : Plane) (hpV : p ∉ (V : Set Plane))
      (hp : p ∈ B i) : ∃! d : D, d.1 = i ∧ p ∈ C d := by
    have hnov := DissectionEdgeOwners.raw_vertex_union_avoidance n v p hpV
    obtain ⟨k,hk,hku⟩ := unique_raw_edge (v i) (B i) (hb i) (hs i) p hp (hnov i)
    have hk' : p ∈ edgeSet (v i k) (v i (ProblemStatement.next k)) := by
      simpa only [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] using hk
    obtain ⟨c,hc,hcu⟩ := unique_cell_on_raw V _ _ (hneq i k) (s i k) (hex i k)
      (hvmem i k) (hvmem i (ProblemStatement.next k)) p hk' hpV
    refine ⟨⟨i,⟨k,c⟩⟩,⟨rfl,hc⟩,?_⟩
    intro d hd
    rcases d with ⟨j,l,e⟩
    obtain ⟨hj,hd⟩ := hd
    change j = i at hj
    subst j
    have hl : l = k := hku l (hraw ⟨i,⟨l,e⟩⟩ p hd)
    subst l
    have he : e = c := hcu e hd
    subst e
    rfl
  exact FiniteClosedCover.cell_partner_of_two_owners (V : Set Plane) C B
    (fun d : D => d.1)
    (fun d => (htop d).1)
    (fun d => (htop d).2.1)
    (fun d => (htop d).2.2.1)
    (fun d => (htop d).2.2.2)
    hmem hfiber
    (fun i p hpV hp => howners i p
      (DissectionEdgeOwners.raw_vertex_union_avoidance n v p hpV) hp)

end
end PolygonDissection.CellOwnerWitness
