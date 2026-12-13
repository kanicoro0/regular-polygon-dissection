import PolygonDissection.DirectedCells
import PolygonDissection.LocalRotationCover

open Set
namespace PolygonDissection.CellIncidence
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells LocalRotationCover CommonEdgeOwners
noncomputable section

variable {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

theorem overlap_boundary (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    {i j : I} (hne : i ≠ j) {p : Plane} (hi : p ∈ Q i) (hj : p ∈ Q j) :
    p ∈ frontier (Q i) := by
  have hd := (hdis (Ne.symm hne)).closure_left isOpen_interior
  rw [hreg j] at hd
  rw [(hc i).frontier_eq]
  exact ⟨hi,fun h => Set.disjoint_left.mp hd hj h⟩

theorem cell_boundary (V : Finset Plane)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) : occurrenceSet v s d ⊆ frontier (Q d.1) := by
  intro p hp
  rw [hb d.1]
  apply mem_iUnion.mpr
  refine ⟨d.2.1,?_⟩
  rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
  exact cell_subset_edge V _ _ _ (hex d.1 d.2.1) d.2.2 hp

theorem cell_endpoints (D : Data n v s Q) (V : Finset Plane)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) :
    occurrenceSet v s d ∩ (V : Set Plane) = {D.start d,D.finish d} := by
  change cellSet (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) d.2.2 ∩
    (V : Set Plane) = _
  rw [cell_vertices V _ _ _ (hex d.1 d.2.1) d.2.2]
  exact (directed_endpoint_set (v d.1) (D.forward d.1) d.2).symm

/-- The whole cell contains each directed endpoint. -/
theorem endpoint_membership (D : Data n v s Q) (V : Finset Plane)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) :
    D.start d ∈ occurrenceSet v s d ∩ (V : Set Plane) ∧
      D.finish d ∈ occurrenceSet v s d ∩ (V : Set Plane) := by
  rw [cell_endpoints D V hex d]
  simp

/-- A cell incident at a vertex can be chosen outgoing without changing
its geometric support: use its twin when necessary. -/
theorem outgoing_cell (D : Data n v s Q) (V : Finset Plane)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) (p : Plane) (hp : p ∈ V)
    (hd : p ∈ occurrenceSet v s d) :
    ∃ e : Occurrence n s, D.start e = p ∧
      (e = d ∨ e = D.twin d) ∧ occurrenceSet v s e = occurrenceSet v s d := by
  have h : p ∈ occurrenceSet v s d ∩ (V : Set Plane) := ⟨hd,hp⟩
  rw [cell_endpoints D V hex d] at h
  rcases mem_insert_iff.mp h with hs | he
  · exact ⟨d,hs.symm,Or.inl rfl,rfl⟩
  · exact ⟨D.twin d,(D.twin_reverse d).1.trans (mem_singleton_iff.mp he).symm,
      Or.inr rfl,D.twin_cell d⟩

/-- At a listed vertex every incident face supplies its unique outgoing
occurrence, including a face in whose raw edge the vertex was inserted. -/
theorem incident_owner (D : Data n v s Q) (V : Finset Plane)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (i : I) (p : Plane) (hp : p ∈ V) (hi : p ∈ frontier (Q i)) :
    ∃ d : Occurrence n s, d.1 = i ∧ D.start d = p := by
  obtain ⟨d,hd,hc⟩ := boundary_cell_cover Q n v s V hb hex hvmem i p hi
  have he : p ∈ occurrenceSet v s d ∩ (V : Set Plane) := ⟨hc,hp⟩
  rw [cell_endpoints D V hex d] at he
  rcases mem_insert_iff.mp he with h | h
  · exact ⟨d,hd,h.symm⟩
  · exact ⟨D.phi d,hd,(D.phi_endpoint d).trans (mem_singleton_iff.mp h).symm⟩

/-- The only geometric requirement not already present in the directed
cell witness is at-most-two ownership away from the common vertices.
It is supplied by the original raw-boundary theorem on the SAME witness. -/
theorem rotation_reaches [Fintype I] (D : Data n v s Q) (V : Finset Plane)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hcover : (⋃ i, Q i) = univ)
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (a b : Occurrence n s) (hab : D.start a = D.start b) :
    ∃ m : ℕ, ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b := by
  classical
  let p := D.start a
  have hpV : p ∈ V := (endpoint_membership D V hex a).1.2
  have hpB : p ∈ frontier (Q a.1) :=
    cell_boundary V hb hex a (endpoint_membership D V hex a).1.1
  have hnotint (i : I) : p ∉ interior (Q i) := by
    by_cases hi : i = a.1
    · rw [hi]
      have h := hpB
      rw [(hc a.1).frontier_eq] at h
      exact h.2
    · have ha := hpB
      rw [(hc a.1).frontier_eq] at ha
      have hd := (hdis (Ne.symm hi)).closure_left isOpen_interior
      rw [hreg a.1] at hd
      exact fun h => Set.disjoint_left.mp hd ha.1 h
  haveI : Finite (Occurrence n s) := by
    dsimp [Occurrence]
    infer_instance
  let H := {d : Occurrence n s // D.start d = p}
  let r : H → H := fun d => ⟨D.rho d.val,(D.rho_start d.val).trans d.property⟩
  let own : H → I := fun d => d.val.1
  have hinj : Function.Injective r := by
    intro d e h
    exact Subtype.ext (D.rho.injective (congrArg Subtype.val h))
  have hown : Function.Injective own := by
    rintro ⟨⟨i,d⟩,hd⟩ ⟨⟨j,e⟩,he⟩ h
    change i = j at h
    subst j
    have hh : d = e := D.start_injective i (hd.trans he.symm)
    subst e
    rfl
  obtain ⟨U,hU,hpU,hQ⟩ := localize_membership Q hc p
  obtain ⟨W,hW,hpW,hC⟩ := localize_membership (occurrenceSet v s)
    (fun d => (cell_topology V _ _ _ (hex d.1 d.2.1) d.2.2).1) p
  obtain ⟨Z,hZ,hpZ,hV⟩ := localize_membership
    (fun q : ↥V => ({q.val} : Set Plane)) (fun _ => isClosed_singleton) p
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ((hU.inter hW).inter hZ)
    p ⟨⟨hpU,hpW⟩,hpZ⟩
  let S := Metric.ball p ε \ {p}
  have hS : IsPreconnected S := punctured_ball p hε
  have havoid (x : Plane) (hx : x ∈ S) : x ∉ V := by
    intro h
    have hp' := hV ⟨x,h⟩ x (hball hx.1).2 (by simp)
    exact hx.2 (mem_singleton_iff.mpr (mem_singleton_iff.mp hp').symm)
  have htouch (d : H) : (S ∩ Q (own d)).Nonempty := by
    have hpd := endpoint_membership D V hex d.val
    have hpF := cell_boundary V hb hex d.val hpd.1.1
    rw [d.property,(hc (own d)).frontier_eq] at hpF
    have hpcl : p ∈ closure (interior (Q (own d))) := (hreg (own d)).symm ▸ hpF.1
    obtain ⟨x,hx,hxi⟩ := mem_closure_iff.mp hpcl (Metric.ball p ε)
      Metric.isOpen_ball (Metric.mem_ball_self hε)
    exact ⟨x,⟨hx,fun he => hnotint (own d) ((mem_singleton_iff.mp he) ▸ hxi)⟩,
      interior_subset hxi⟩
  have hocc (i : I) (hi : (S ∩ Q i).Nonempty) : ∃ d : H, own d = i := by
    obtain ⟨x,hx,hxi⟩ := hi
    have hpi := hQ i x (hball hx.1).1.1 hxi
    have hpF : p ∈ frontier (Q i) := by
      rw [(hc i).frontier_eq]
      exact ⟨hpi,hnotint i⟩
    obtain ⟨d,hd,hs⟩ := incident_owner D V hb hex hvmem i p hpV hpF
    exact ⟨⟨d,hs⟩,hd⟩
  have hoverlap (d e : H) (hne : d ≠ e)
      (hh : (S ∩ (Q (own d) ∩ Q (own e))).Nonempty) :
      r d = e ∨ r e = d := by
    obtain ⟨x,hx,hd,he⟩ := hh
    have hne' : own d ≠ own e := fun h => hne (hown h)
    have hxf := overlap_boundary hc hreg hdis hne' hd he
    obtain ⟨c,hci,hxc⟩ := boundary_cell_cover Q n v s V hb hex hvmem (own d) x hxf
    have hct : x ∈ occurrenceSet v s (D.twin c) := (D.twin_cell c).symm ▸ hxc
    have hownerT : (D.twin c).1 = own e := by
      have hq := cell_boundary V hb hex (D.twin c) hct
      rw [(hc (D.twin c).1).frontier_eq] at hq
      rcases htwo x (havoid x hx) (own d) (own e) (D.twin c).1 hne' hd he hq.1 with h | h
      · exact False.elim (D.twin_other c (h.trans hci.symm))
      · exact h
    have hpc := hC c x (hball hx.1).1.2 hxc
    obtain ⟨f,hf,hfc,_⟩ := outgoing_cell D V hex c p hpV hpc
    let g : H := ⟨f,hf⟩
    rcases hfc with h | h
    · have hg : g = d := hown (by change f.1 = _; rw [h,hci])
      have hr : r g = e := hown (by
        change (D.twin f).1 = _
        rw [h,hownerT])
      exact Or.inl (hg ▸ hr)
    · have hg : g = e := hown (by change f.1 = _; rw [h,hownerT])
      have hr : r g = d := hown (by
        change (D.twin f).1 = _
        rw [h,D.twin_involutive c,hci])
      exact Or.inr (hg ▸ hr)
  have hall : S ⊆ ⋃ i, Q i := by rw [hcover]; exact subset_univ _
  let aa : H := ⟨a,rfl⟩
  let bb : H := ⟨b,hab.symm⟩
  obtain ⟨m,hm⟩ := local_rotation_reaches Q S own r hinj hc hS hall hown htouch hocc hoverlap aa bb
  have hiter (k : ℕ) (d : H) : ((r^[k]) d).val =
      ((D.rho : Occurrence n s → Occurrence n s)^[k]) d.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change D.rho ((r^[k]) d).val = _
      rw [ih]
  exact ⟨m,(hiter m aa).symm.trans (congrArg Subtype.val hm)⟩


/-- The retained raw witness, not a new choice of boundaries, supplies
the two-owner constraint needed for the punctured-neighborhood argument. -/
theorem original_at_most_two {A : Type*} [Fintype A]
    (X : Set Plane) (P : A → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (n : Option A → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l))) :
    ∀ x ∉ (Finset.univ.biUnion (fun i => Finset.univ.image (v i)) : Finset Plane),
      ∀ i j k : Option A, i ≠ j → x ∈ withExterior X P i →
      x ∈ withExterior X P j → x ∈ withExterior X P k → k = i ∨ k = j := by
  classical
  let Q := withExterior X P
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  intro x hx i j k hij hi hj hk
  have hanchor : ∃ a : A, x ∈ frontier (P a) := by
    cases i with
    | some a => exact ⟨a,overlap_boundary hc hreg hpair hij hi hj⟩
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some a => exact ⟨a,overlap_boundary hc hreg hpair (Ne.symm hij) hj hi⟩
  obtain ⟨a,ha⟩ := hanchor
  obtain ⟨b,c,hbc,ho⟩ := CommonStraightChart.raw_boundaries_exactly_two Q hc hreg hpair hall
    n hn v hv hb hs x (DissectionEdgeOwners.raw_vertex_union_avoidance n v x hx)
    (some a) (hP a) ha
  rcases (ho i).mp hi with h | h <;>
    rcases (ho j).mp hj with h' | h'
  · exact False.elim (hij (h.trans h'.symm))
  · rcases (ho k).mp hk with hk' | hk'
    · exact Or.inl (hk'.trans h.symm)
    · exact Or.inr (hk'.trans h'.symm)
  · rcases (ho k).mp hk with hk' | hk'
    · exact Or.inr (hk'.trans h'.symm)
    · exact Or.inl (hk'.trans h.symm)
  · exact False.elim (hij (h.trans h'.symm))

/-- Original dissection supplies a directed witness with single-cycle
rotation at every start vertex. The count of labels is unrestricted. -/
theorem dissection_rotation {A : Type*} [Fintype A]
    (X : Set Plane) (P : A → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option A → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) ∧
      ∃ D : Data n v s (withExterior X P), ∀ a b,
        D.start a = D.start b → ∃ m : ℕ,
          ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b := by
  classical
  obtain ⟨n,v,s,hn,hv,hb,hs,hex,⟨D⟩⟩ :=
    dissection_directed_cells X P hX hP hcover hdis
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hvmem (i : Option A) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  refine ⟨n,v,s,hn,hv,hb,hs,hex,D,?_⟩
  exact rotation_reaches D V hb hex hvmem hc hreg hpair hall
    (original_at_most_two X P hX hP hcover hdis n v hn hv hb hs)


/-- An edge-invariant vertex label is constant on the boundary of each
face. We only use the already supplied face permutation and reachability. -/
theorem face_vertex_label {L : Type*} (D : Data n v s Q)
    (label : Plane → L)
    (hstep : ∀ d, label (D.start d) = label (D.finish d))
    (i : I) (a b : FaceCell (s i)) :
    label (D.start ⟨i,a⟩) = label (D.start ⟨i,b⟩) := by
  have hnext (d : FaceCell (s i)) :
      label (D.start ⟨i,d⟩) = label (D.start ⟨i,D.face i d⟩) := by
    have h := D.phi_endpoint ⟨i,d⟩
    change D.start ⟨i,D.face i d⟩ = D.finish ⟨i,d⟩ at h
    rw [h]
    exact hstep ⟨i,d⟩
  have hiter (m : ℕ) : label (D.start ⟨i,a⟩) =
      label (D.start ⟨i,((D.face i : FaceCell (s i) → FaceCell (s i))^[m]) a⟩) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hnext _)
  obtain ⟨m,hm⟩ := D.reaches i a b
  simpa only [hm] using hiter m

/-- Every face has at least one start occurrence, on the same witness. -/
theorem face_nonempty (D : Data n v s Q) (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) (i : I) :
    Nonempty (FaceCell (s i)) := by
  have hn' : 0 < n i := by have h := hn i; omega
  let k : Fin (n i) := ⟨0,hn'⟩
  have hp : v i k ∈ frontier (Q i) := by
    rw [hb i]
    refine mem_iUnion.mpr ⟨k,?_⟩
    rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨0,⟨le_refl _,zero_le_one⟩,by simp [edgePoint]⟩
  obtain ⟨⟨j,d⟩,he,_⟩ := incident_owner D V hb hex hvmem i (v i k) (hvmem i k) hp
  change j = i at he
  subst j
  exact ⟨d⟩

/-- Global raw graph connectivity in invariant-label form. No graph
quotient, spanning tree, connectivity of the interiors, or local
rotation-cycle theorem is required. -/
theorem vertex_label_constant [Fintype I] {L : Type*} (D : Data n v s Q)
    (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hcover : (⋃ i, Q i) = univ)
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (label : Plane → L)
    (hstep : ∀ d, label (D.start d) = label (D.finish d))
    (a b : Occurrence n s) :
    label (D.start a) = label (D.start b) := by
  classical
  let f (i : I) : FaceCell (s i) :=
    Classical.choice (face_nonempty D V hn hb hex hvmem i)
  let c (i : I) := label (D.start ⟨i,f i⟩)
  have hcval (d : Occurrence n s) : c d.1 = label (D.start d) :=
    face_vertex_label D label hstep d.1 (f d.1) d.2
  have htouched (i : I) : ((univ : Set Plane) ∩ Q i).Nonempty := by
    let d : Occurrence n s := ⟨i,f i⟩
    have h := cell_boundary V hb hex d (endpoint_membership D V hex d).1.1
    rw [(hc i).frontier_eq] at h
    exact ⟨D.start d,mem_univ _,h.1⟩
  have hcompat (i j : I) (x : Plane) (_ : x ∈ (univ : Set Plane))
      (hi : x ∈ Q i) (hj : x ∈ Q j) : c i = c j := by
    by_cases hij : i = j
    · rw [hij]
    have hxi := overlap_boundary hc hreg hdis hij hi hj
    have hxj := overlap_boundary hc hreg hdis (Ne.symm hij) hj hi
    by_cases hxV : x ∈ V
    · obtain ⟨d,hd,hxd⟩ := incident_owner D V hb hex hvmem i x hxV hxi
      obtain ⟨e,he,hxe⟩ := incident_owner D V hb hex hvmem j x hxV hxj
      have h1 := hcval d
      have h2 := hcval e
      rw [hd,hxd] at h1
      rw [he,hxe] at h2
      exact h1.trans h2.symm
    · obtain ⟨d,hd,hxd⟩ := boundary_cell_cover Q n v s V hb hex hvmem i x hxi
      have ht : x ∈ occurrenceSet v s (D.twin d) := (D.twin_cell d).symm ▸ hxd
      have htQ := cell_boundary V hb hex (D.twin d) ht
      rw [(hc (D.twin d).1).frontier_eq] at htQ
      have he : (D.twin d).1 = j := by
        rcases htwo x hxV i j (D.twin d).1 hij hi hj htQ.1 with h | h
        · exact False.elim (D.twin_other d (h.trans hd.symm))
        · exact h
      have h1 := hcval d
      have h2 := hcval (D.twin d)
      rw [hd] at h1
      have hrev : D.start (D.twin d) = D.finish d := (D.twin_reverse d).1
      rw [he,hrev] at h2
      exact h1.trans ((hstep d).trans h2.symm)
  have hall : (univ : Set Plane) ⊆ ⋃ i, Q i := by
    rw [hcover]
  have he := FiniteClosedCover.label_constant univ Q c
    (isPreconnected_univ : IsPreconnected (univ : Set Plane))
    hc hall hcompat (htouched a.1) (htouched b.1)
  exact (hcval a).symm.trans (he.trans (hcval b))

/-- The invariant-label theorem yields reachability between any two
geometric start vertices by the actual directed cells. Twin reversal
is not required as a separate graph symmetry axiom. -/
theorem vertex_reachable [Fintype I] (D : Data n v s Q)
    (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hcover : (⋃ i, Q i) = univ)
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (a b : Occurrence n s) :
    Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b) := by
  let E (p q : Plane) : Prop := ∃ d, D.start d = p ∧ D.finish d = q
  let label (p : Plane) : Prop := Relation.ReflTransGen E (D.start a) p
  have hstep (d : Occurrence n s) : label (D.start d) = label (D.finish d) := by
    apply propext
    constructor
    · intro h
      exact h.tail ⟨d,rfl,rfl⟩
    · intro h
      exact h.tail ⟨D.twin d,(D.twin_reverse d).1,(D.twin_reverse d).2⟩
  have h := vertex_label_constant D V hn hb hex hvmem hc hreg hdis hcover htwo label hstep a b
  change label (D.start b)
  rw [← h]


/-- Every common raw vertex is a start of an actual refined occurrence,
and every such start is a common raw vertex. -/
theorem start_range_eq [Fintype I] (D : Data n v s Q)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
        (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) :
    Set.range D.start =
      (↑(Finset.univ.biUnion (fun j => Finset.univ.image (v j))) : Set Plane) := by
  classical
  let V : Finset Plane := Finset.univ.biUnion (fun j => Finset.univ.image (v j))
  have hvmem (i : I) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
  ext p
  constructor
  · rintro ⟨d,rfl⟩
    exact (endpoint_membership D V hex d).1.2
  · intro hp
    change p ∈ V at hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hi
    have hpf : p ∈ frontier (Q i) := by
      rw [← hk,hb i]
      refine mem_iUnion.mpr ⟨k,?_⟩
      rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
      exact ⟨0,⟨le_refl _,zero_le_one⟩,by simp [edgePoint]⟩
    obtain ⟨d,_,hd⟩ := incident_owner D V hb hex hvmem i p hp hpf
    exact ⟨d,hd⟩

/-- W1 connectivity interface: the original geometry gives a single
directed witness with both local rotation and global vertex reachability.
The same raw vertex set is exactly the range of its start map. -/
theorem dissection_connected {A : Type*} [Fintype A]
    (X : Set Plane) (P : A → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option A → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) ∧
      ∃ D : Data n v s (withExterior X P),
        Set.range D.start =
          (↑(Finset.univ.biUnion (fun j => Finset.univ.image (v j))) : Set Plane) ∧
        (∀ a b, D.start a = D.start b → ∃ m : ℕ,
          ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b) ∧
        (∀ a b, Relation.ReflTransGen
          (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
          (D.start a) (D.start b)) := by
  classical
  obtain ⟨n,v,s,hn,hv,hb,hs,hex,D,hrot⟩ :=
    dissection_rotation X P hX hP hcover hdis
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hvmem (i : Option A) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  refine ⟨n,v,s,hn,hv,hb,hs,hex,D,start_range_eq D hb hex,hrot,?_⟩
  exact vertex_reachable D V hn hb hex hvmem hc hreg hpair hall
    (original_at_most_two X P hX hP hcover hdis n v hn hv hb hs)

end
end PolygonDissection.CellIncidence
