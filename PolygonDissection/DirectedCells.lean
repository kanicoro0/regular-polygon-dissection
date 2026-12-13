import PolygonDissection.CornerOrientation

open Set
namespace PolygonDissection.DirectedCells
open CellOwnerWitness CellFaceOrder CellOrientation CornerOrientation
open GeometricSubdivision LocalPolygonGeometry CommonEdgeOwners AffineSectorTransport

noncomputable section

def directedStart {n : ℕ} (v : Fin n → Plane) {s : Fin n → Finset ℝ}
    (forward : Bool) (d : FaceCell s) : Plane :=
  if forward then startPoint v d else endPoint v d

def directedEnd {n : ℕ} (v : Fin n → Plane) {s : Fin n → Finset ℝ}
    (forward : Bool) (d : FaceCell s) : Plane :=
  if forward then endPoint v d else startPoint v d

theorem inverse_iterate_cancel {A : Type*} (e : Equiv.Perm A) (a : A) (m : ℕ) :
    ((e.symm : A → A)^[m]) (((e : A → A)^[m]) a) = a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply (e.symm : A → A),
      Function.iterate_succ_apply' (e : A → A),e.symm_apply_apply]
    exact ih

theorem inverse_reaches {A : Type*} (e : Equiv.Perm A)
    (h : ∀ a b : A, ∃ m : ℕ, ((e : A → A)^[m]) a = b) :
    ∀ a b : A, ∃ m : ℕ, ((e.symm : A → A)^[m]) a = b := by
  intro a b
  obtain ⟨m,hm⟩ := h b a
  exact ⟨m,hm ▸ inverse_iterate_cancel e b m⟩

/-- Changing the orientation of an entire face only exchanges the
endpoints and takes the inverse permutation. All cycle and vertex
injectivity properties survive; no new boundary ordering is built. -/
theorem orient_face {n : ℕ} (v : Fin n → Plane) (s : Fin n → Finset ℝ)
    (forward : Bool)
    (f : Equiv.Perm (FaceCell s))
    (hf : ∀ d, startPoint v (f d) = endPoint v d)
    (hinj : Function.Injective (startPoint v : FaceCell s → Plane))
    (hreach : ∀ a b : FaceCell s, ∃ m : ℕ, ((f : FaceCell s → FaceCell s)^[m]) a = b) :
    ∃ g : Equiv.Perm (FaceCell s),
      (∀ d, directedStart v forward (g d) = directedEnd v forward d) ∧
      Function.Injective (directedStart v forward : FaceCell s → Plane) ∧
      (∀ a b : FaceCell s, ∃ m : ℕ, ((g : FaceCell s → FaceCell s)^[m]) a = b) := by
  cases forward
  · refine ⟨f.symm,?_,?_,inverse_reaches f hreach⟩
    · intro d
      change endPoint v (f.symm d) = startPoint v d
      have h := hf (f.symm d)
      rw [f.apply_symm_apply] at h
      exact h.symm
    · intro a b h
      change endPoint v a = endPoint v b at h
      exact f.injective (hinj ((hf a).trans (h.trans (hf b).symm)))
  · exact ⟨f,hf,hinj,hreach⟩

theorem midpoint_raw (a b : Plane) (u w : ℝ) :
    edgePoint (edgePoint a b u) (edgePoint a b w) (1/2) =
      edgePoint a b ((u+w)/2) := by
  apply Prod.ext <;> dsimp [edgePoint] <;> ring

theorem cell_left_germ (P : Set Plane) {n : ℕ} (v : Fin n → Plane)
    (s : Fin n → Finset ℝ) (forward : Bool)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1)
    (hbit : ∀ k t, 0 < t → t < 1 →
      SideAt P (v k) (v (ProblemStatement.next k))
        (edgePoint (v k) (v (ProblemStatement.next k)) t) forward)
    (d : FaceCell s) :
    SideAt P (directedStart v forward d) (directedEnd v forward d)
      (edgePoint (directedStart v forward d) (directedEnd v forward d) (1/2)) true := by
  let a := v d.1
  let b := v (ProblemStatement.next d.1)
  let u := lower d.2
  let w := upper d.2
  have huw : u < w := d.2.property.1
  have hu0 : 0 ≤ u := (hbound d.1 _ d.2.val.1.property).1
  have hw1 : w ≤ 1 := (hbound d.1 _ d.2.val.2.property).2
  have h := hbit d.1 ((u+w)/2) (by linarith) (by linarith)
  have hh := sideAt_subsegment P a b (edgePoint a b ((u+w)/2)) u w huw forward h
  cases forward
  · change SideAt P (edgePoint a b w) (edgePoint a b u)
      (edgePoint (edgePoint a b w) (edgePoint a b u) (1/2)) true
    rw [midpoint_raw,add_comm w u]
    exact sideAt_reverse P _ _ _ false hh
  · change SideAt P (edgePoint a b u) (edgePoint a b w)
      (edgePoint (edgePoint a b u) (edgePoint a b w) (1/2)) true
    rw [midpoint_raw]
    exact hh

theorem directed_endpoints_ne {n : ℕ} (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v) {s : Fin n → Finset ℝ}
    (forward : Bool) (d : FaceCell s) :
    directedStart v forward d ≠ directedEnd v forward d := by
  have hab : v d.1 ≠ v (ProblemStatement.next d.1) := by
    intro h
    exact SimplePolygonLocal.next_ne_self hn d.1 ((hv h).symm)
  have h : startPoint v d ≠ endPoint v d := by
    intro he
    exact (ne_of_lt d.2.property.1) (edgePoint_injective _ _ hab he)
  cases forward
  · exact h.symm
  · exact h

theorem directed_endpoint_set {n : ℕ} (v : Fin n → Plane)
    {s : Fin n → Finset ℝ} (forward : Bool) (d : FaceCell s) :
    ({directedStart v forward d,directedEnd v forward d} : Set Plane) =
      {startPoint v d,endPoint v d} := by
  cases forward
  · change ({endPoint v d,startPoint v d} : Set Plane) = {startPoint v d,endPoint v d}
    ext x
    simp only [mem_insert_iff,mem_singleton_iff,or_comm]
  · rfl

/-- Retain the existing dependent occurrence type. A face permutation
is stored per label, and the global permutation is their sigma sum.
This data is an output of the geometric theorem, not a new assumption
on the original problem. -/
structure Data {I : Type*} (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (s : ∀ i, Fin (n i) → Finset ℝ) (Q : I → Set Plane) where
  forward : I → Bool
  face : ∀ i, Equiv.Perm (FaceCell (s i))
  twin : Occurrence n s → Occurrence n s
  twin_involutive : Function.Involutive twin
  twin_other : ∀ d, (twin d).1 ≠ d.1
  twin_cell : ∀ d, occurrenceSet v s (twin d) = occurrenceSet v s d
  endpoint : ∀ i (d : FaceCell (s i)), directedStart (v i) (forward i) (face i d) =
    directedEnd (v i) (forward i) d
  start_injective : ∀ i, Function.Injective
    (directedStart (v i) (forward i) : FaceCell (s i) → Plane)
  reaches : ∀ i (a b : FaceCell (s i)),
    ∃ m : ℕ, (((face i : FaceCell (s i) → FaceCell (s i))^[m]) a) = b
  left_germ : ∀ i (d : FaceCell (s i)), SideAt (Q i)
    (directedStart (v i) (forward i) d) (directedEnd (v i) (forward i) d)
    (edgePoint (directedStart (v i) (forward i) d)
      (directedEnd (v i) (forward i) d) (1/2)) true
  nondegenerate : ∀ i (d : FaceCell (s i)), directedStart (v i) (forward i) d ≠
    directedEnd (v i) (forward i) d
  twin_reverse : ∀ d,
    directedStart (v (twin d).1) (forward (twin d).1) (twin d).2 =
      directedEnd (v d.1) (forward d.1) d.2 ∧
    directedEnd (v (twin d).1) (forward (twin d).1) (twin d).2 =
      directedStart (v d.1) (forward d.1) d.2

def Data.phi {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) : Equiv.Perm (Occurrence n s) :=
  Equiv.sigmaCongrRight D.face

def Data.start {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) : Plane :=
  directedStart (v d.1) (D.forward d.1) d.2

def Data.finish {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) : Plane :=
  directedEnd (v d.1) (D.forward d.1) d.2

theorem Data.phi_endpoint {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) :
    D.start (D.phi d) = D.finish d := D.endpoint d.1 d.2

theorem Data.twin_ne {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) :
    D.twin d ≠ d := fun h => D.twin_other d (congrArg Sigma.fst h)

/-- Rotation is a permutation preserving the start vertex. Fixed-point
freeness and one orbit per vertex are separate geometric facts. -/
def Data.rho {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) : Equiv.Perm (Occurrence n s) :=
  (show Equiv.Perm (Occurrence n s) from
    ⟨D.twin,D.twin,D.twin_involutive,D.twin_involutive⟩).trans D.phi

theorem Data.rho_start {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) :
    D.start (D.rho d) = D.start d := by
  change D.start (D.phi (D.twin d)) = D.start d
  rw [D.phi_endpoint]
  exact (D.twin_reverse d).2


theorem Data.rho_ne {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) :
    D.rho d ≠ d := by
  intro h
  have he := congrArg Sigma.fst h
  change (D.twin d).1 = d.1 at he
  exact D.twin_other d he

/-- On a vertex fiber the owner projection is injective. In particular
the degree is bounded by the number of faces without sorting rays. -/
theorem Data.vertex_degree_le {I : Type*} [Fintype I]
    {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (p : Plane) :
    Nat.card {d : Occurrence n s // D.start d = p} ≤ Fintype.card I := by
  classical
  letI : Fintype (Occurrence n s) := Fintype.ofFinite _
  letI : Fintype {d : Occurrence n s // D.start d = p} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_injective (fun d : {d : Occurrence n s // D.start d = p} => d.val.1)
  rintro ⟨⟨i,a⟩,ha⟩ ⟨⟨j,b⟩,hb⟩ h
  change i = j at h
  subst j
  have he : a = b := D.start_injective i (ha.trans hb.symm)
  subst b
  rfl

/-- The actual boundary witness and exact subdivision produce the
directed face data. No orientation or rotation hypothesis is added. -/
theorem assemble {I : Type*} [Fintype I]
    (Q : I → Set Plane) (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (s : ∀ i, Fin (n i) → Finset ℝ) (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (twin : Occurrence n s → Occurrence n s) (ht : Function.Involutive twin)
    (htcell : ∀ d, occurrenceSet v s (twin d) = occurrenceSet v s d)
    (htother : ∀ d, (twin d).1 ≠ d.1) :
    Nonempty (Data n v s Q) := by
  classical
  have h0 (i : I) (k : Fin (n i)) : 0 ∈ s i k :=
    (hex i k 0).mpr ⟨le_refl _,zero_le_one,by simpa [edgePoint] using hvmem i k⟩
  have h1 (i : I) (k : Fin (n i)) : 1 ∈ s i k :=
    (hex i k 1).mpr ⟨zero_le_one,le_refl _,by
      simpa [edgePoint] using hvmem i (ProblemStatement.next k)⟩
  have hbound (i : I) (k : Fin (n i)) (t : ℝ) (hm : t ∈ s i k) :
      0 ≤ t ∧ t ≤ 1 := ⟨((hex i k t).mp hm).1,((hex i k t).mp hm).2.1⟩
  have hbits (i : I) := raw_face_side (Q i) (v i) (hn i) (hv i) (hb i) (hs i) (hc i) (hreg i)
  choose bit hbit using hbits
  have hfaces (i : I) :
      ∃ g : Equiv.Perm (FaceCell (s i)),
        (∀ d, directedStart (v i) (bit i) (g d) = directedEnd (v i) (bit i) d) ∧
        Function.Injective (directedStart (v i) (bit i) : FaceCell (s i) → Plane) ∧
        (∀ a b : FaceCell (s i), ∃ m : ℕ, ((g : FaceCell (s i) → FaceCell (s i))^[m]) a = b) := by
    obtain ⟨f,hf⟩ := face_successor (s i) (h0 i) (h1 i) (hbound i)
    exact orient_face (v i) (s i) (bit i) f
      (face_successor_endpoint (v i) f hf)
      (startPoint_injective (v i) (hn i) (hv i) (hs i) (s i) (hbound i))
      (face_iterate_reaches (s i) (hbound i) f hf)
  choose g hg hginj hgreach using hfaces
  have hleft (i : I) (d : FaceCell (s i)) :=
    cell_left_germ (Q i) (v i) (s i) (bit i) (hbound i) (hbit i) d
  have hne (i : I) (d : FaceCell (s i)) :=
    directed_endpoints_ne (v i) (hn i) (hv i) (bit i) d
  refine ⟨⟨bit,g,twin,ht,htother,htcell,hg,hginj,hgreach,hleft,hne,?_⟩⟩
  intro d
  let e := twin d
  have hset : ({directedStart (v e.1) (bit e.1) e.2,
      directedEnd (v e.1) (bit e.1) e.2} : Set Plane) =
      {directedStart (v d.1) (bit d.1) d.2,
      directedEnd (v d.1) (bit d.1) d.2} := by
    rw [directed_endpoint_set,directed_endpoint_set]
    exact occurrence_endpoint_pair v s V hex e d (htcell d)
  exact left_germs_force_swap (Q e.1) (Q d.1) _ _ _ _
    (hne e.1 e.2) hset (hdis (htother d)) (hleft e.1 e.2) (hleft d.1 d.2)

/-- Original dissection to directed cell data, retaining the exact same
raw witness and subdivision, for all real pieces and the exterior. -/
theorem dissection_directed_cells {I : Type*} [Fintype I]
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
        edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) ∧
      Nonempty (Data n v s (withExterior X P)) := by
  classical
  obtain ⟨n,v,s,hn,hv,hb,hs,hex,twin,ht,htpair⟩ :=
    dissection_cell_pairing X P hX hP hcover hdis
  obtain ⟨hc,hreg,_,hpair⟩ := withExterior_data X P hX hP hcover hdis
  refine ⟨n,v,s,hn,hv,hb,hs,hex,?_⟩
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hvmem (i : Option I) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  exact assemble (withExterior X P) n v s V hn hv hb hs hex hvmem hc hreg hpair
    twin ht (fun d => (htpair d).2.1) (fun d => (htpair d).2.2)

end
end PolygonDissection.DirectedCells
