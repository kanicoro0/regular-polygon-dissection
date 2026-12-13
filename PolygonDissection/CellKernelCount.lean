import PolygonDissection.CellCycleSpace

/-! Recovery draft after the previous Work session stopped.
All results in this file require a new Lean build and dependency audit.
The checked CellCycleSpace and its dependencies are unchanged. -/

open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelCount
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness DirectedCells CellIncidence CellEdgeGraph RayParityPlane CellCycleSpace
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : DecidableEq I := Classical.decEq I
local instance : Fintype (Occurrence n s) := Fintype.ofFinite _
local instance (D : Data n v s Q) (c : ℝ) : Fintype (Edge D c) := Fintype.ofFinite _

variable (D : Data n v s Q) (c : ℝ)
  (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d))
  (V : Finset Plane) (hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V)

include hnv in
/-- Euler on the exact same finite graph and face witness. -/
theorem euler
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hbound : ∀ i, ProblemStatement.SimpleBoundary (Q i))
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b)
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (hoff : ∀ e f : Edge D c, f ≠ e →
      edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
        edgeSet (D.start f.val) (D.finish f.val))
    (hconn : ∀ a b, Relation.ReflTransGen
      (ReducedIncidence.Adj (source D c V hends) (target D c V hends)) a b)
    (r : ↥V) (i₀ : I) :
    Fintype.card I + Fintype.card ↥V = Fintype.card (Edge D c) + 2 := by
  classical
  have hi := ReducedIncidence.potential_injective_of_constant (K := ZMod 2) i₀
    (fun e : Edge D c => e.val.1) (fun e => (D.twin e.val).1)
    (fun l he i => face_labels_constant D c hnv V l hn hb hex hvmem hrot hreach he i₀ i)
  have hk := potential_range_eq_kernel D c hnv V hends hb hex hbound hc hreg hdis hoff r i₀
  have h := ReducedIncidence.face_count_identity (K := ZMod 2) r
    (source D c V hends) (target D c V hends) (hconn r) _ hi hk
  have hf := ReducedIncidence.root_card i₀
  omega

/-- Outgoing dart count; the twin bijection makes it the usual degree. -/
def degree (p : Plane) : ℕ := by
  classical
  exact ∑ d : Occurrence n s, if D.start d = p then 1 else 0

include hends in
theorem degree_sum :
    (∑ p : ↥V, degree D p.val) = Fintype.card (Occurrence n s) := by
  classical
  unfold degree
  rw [Finset.sum_comm]
  have hsingle (d : Occurrence n s) :
      (∑ p : ↥V, if D.start d = p.val then (1 : ℕ) else 0) = 1 := by
    let p₀ : ↥V := ⟨D.start d,(hends d).1⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀]
    · intro b _ hb
      have hne : D.start d ≠ b.val := fun h => hb (Subtype.ext h.symm)
      simp [hne]
    · simp
  simp_rw [hsingle]
  simp

theorem degree_ge_two (p : Plane) (d : Occurrence n s) (hd : D.start d = p) :
    2 ≤ degree D p := by
  classical
  have hrot : D.start (D.rho d) = p := (D.rho_start d).trans hd
  have hn := D.rho_ne d
  have h (e : Occurrence n s) :
      (if e = d then (1 : ℕ) else 0) + (if e = D.rho d then 1 else 0) ≤
        (if D.start e = p then 1 else 0) := by
    by_cases he : e = d
    · subst e
      simp [hd,Ne.symm hn]
    · by_cases hf : e = D.rho d
      · subst e
        simp [hn,hrot]
      · simp [he,hf]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => h e)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq' d (fun _ => (1 : ℕ)),
    Fintype.sum_ite_eq' (D.rho d) (fun _ => (1 : ℕ))] at hs
  exact hs

include hnv hends in
theorem degree_surplus
    (hrange : Set.range D.start = (V : Set Plane))
    (heuler : Fintype.card I + Fintype.card ↥V = Fintype.card (Edge D c) + 2) :
    (∑ p : ↥V, (degree D p.val - 2)) + 4 = 2 * Fintype.card I := by
  classical
  have hd (p : ↥V) : 2 ≤ degree D p.val := by
    have hp : p.val ∈ Set.range D.start := by rw [hrange]; exact p.property
    obtain ⟨d,hd⟩ := hp
    exact degree_ge_two D p.val d hd
  have hsum := degree_sum D V hends
  have hcard := Fintype.card_congr (dartEquiv D c hnv)
  rw [Fintype.card_prod,Fintype.card_bool] at hcard
  have hsplit : (∑ p : ↥V, ((degree D p.val - 2) + 2)) =
      ∑ p : ↥V, degree D p.val := by
    apply Finset.sum_congr rfl
    intro p _
    exact Nat.sub_add_cancel (hd p)
  have htwo : (∑ _p : ↥V, (2 : ℕ)) = 2 * Fintype.card ↥V := by
    simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib,htwo] at hsplit
  have hcards : Fintype.card (Occurrence n s) = 2 * Fintype.card (Edge D c) := by
    calc
      _ = Fintype.card (Edge D c) * 2 := hcard.symm
      _ = _ := Nat.mul_comm _ _
  rw [hcards] at hsum
  omega

/-- Start and owner together identify a dart. -/
theorem same_start_owner (a b : Occurrence n s)
    (hs : D.start a = D.start b) (ho : a.1 = b.1) : a = b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i = j at ho
  subst j
  have he : a = b := D.start_injective i hs
  subst b
  rfl

/-- Compare the outgoing indicator sum with the vertex fiber's cardinality. -/
theorem degree_eq_card (p : Plane) :
    degree D p = Nat.card {d : Occurrence n s // D.start d = p} := by
  classical
  let T : Finset (Occurrence n s) := Finset.univ.filter (fun d => D.start d = p)
  letI : Fintype {d : Occurrence n s // D.start d = p} := Fintype.ofFinite _
  let e : ↥T ≃ {d : Occurrence n s // D.start d = p} :=
    { toFun := fun d => ⟨d.val,(Finset.mem_filter.mp d.property).2⟩
      invFun := fun d => ⟨d.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hT : degree D p = T.card := by
    unfold degree
    rw [← Finset.sum_filter]
    simp [T]
  rw [hT,← Fintype.card_coe T,Fintype.card_congr e,Nat.card_eq_fintype_card]

section Exterior
variable {A : Type*} [Fintype A]
  {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : Option A → Set Plane}
  (D' : Data n' v' s' Q')

/-- A port is an outgoing internal half-edge, not an exterior edge. -/
def ports (p : Plane) : ℕ := by
  classical
  exact ∑ d : Occurrence n' s', if D'.start d = p ∧ d.1 ≠ none ∧
    (D'.twin d).1 ≠ none then 1 else 0

/-- A vertex on the exterior face has precisely two boundary half-edges.
The second one is rho^-1 of the unique exterior-owned outgoing dart. -/
theorem exterior_ports (p : Plane) (a : Occurrence n' s')
    (ha : D'.start a = p) (hao : a.1 = none) :
    ports D' p = degree D' p - 2 := by
  classical
  let b := D'.rho.symm a
  have hr : D'.rho b = a := D'.rho.apply_symm_apply a
  have hb : D'.start b = p := by
    rw [← D'.rho_start b,hr,ha]
  have hbo : (D'.twin b).1 = none := by
    change (D'.rho b).1 = none
    rw [hr,hao]
  have hna : (D'.twin a).1 ≠ none := by
    rw [← hao]
    exact D'.twin_other a
  have hnb : b.1 ≠ none := by
    rw [← hbo]
    exact (D'.twin_other b).symm
  have hne : a ≠ b := by
    intro h
    apply hnb
    rw [← h]
    exact hao
  have hx (d : Occurrence n' s') : D'.start d = p ∧ d.1 = none ↔ d = a := by
    constructor
    · intro h
      exact same_start_owner D' d a (h.1.trans ha.symm) (h.2.trans hao.symm)
    · rintro rfl
      exact ⟨ha,hao⟩
  have hy (d : Occurrence n' s') :
      D'.start d = p ∧ (D'.twin d).1 = none ↔ d = b := by
    constructor
    · intro h
      apply D'.rho.injective
      have hh : D'.rho d = a := same_start_owner D' _ a
        ((D'.rho_start d).trans (h.1.trans ha.symm)) (h.2.trans hao.symm)
      rw [hh,hr]
    · rintro rfl
      exact ⟨hb,hbo⟩
  have hsplit (d : Occurrence n' s') :
      (if D'.start d = p then (1 : ℕ) else 0) =
        (if D'.start d = p ∧ d.1 ≠ none ∧ (D'.twin d).1 ≠ none then 1 else 0) +
          (if d = a then 1 else 0) + (if d = b then 1 else 0) := by
    by_cases hd : d = a
    · subst d
      simp [ha,hao,hne]
    · by_cases he : d = b
      · subst d
        simp [hb,hbo,Ne.symm hne]
      · by_cases hp : D'.start d = p
        · have h1 : d.1 ≠ none := fun h => hd ((hx d).mp ⟨hp,h⟩)
          have h2 : (D'.twin d).1 ≠ none := fun h => he ((hy d).mp ⟨hp,h⟩)
          simp [hd,he,hp,h1,h2]
        · simp [hd,he,hp]
  have hsum : degree D' p = ports D' p + 1 + 1 := by
    unfold degree ports
    simp_rw [hsplit,Finset.sum_add_distrib]
    rw [Fintype.sum_ite_eq' a (fun _ => (1 : ℕ)),
      Fintype.sum_ite_eq' b (fun _ => (1 : ℕ))]
  omega

/-- Boundary detection is defined by the actual exterior face, not a
separate geometric test or a choice of an independent boundary witness. -/
def onExterior (p : Plane) : Prop :=
  ∃ d : Occurrence n' s', D'.start d = p ∧ d.1 = none

theorem exterior_iff_frontier (V' : Finset Plane)
    (hb : ∀ i, frontier (Q' i) = ⋃ k, ProblemStatement.edge (v' i) k)
    (hex : ∀ i k t, t ∈ s' i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v' i k) (v' i (ProblemStatement.next k)) t ∈ V')
    (hvmem : ∀ i k, v' i k ∈ V')
    (p : Plane) (hp : p ∈ V') :
    onExterior D' p ↔ p ∈ frontier (Q' none) := by
  constructor
  · rintro ⟨d,hd,ho⟩
    have h := cell_boundary V' hb hex d (endpoint_membership D' V' hex d).1.1
    simpa only [hd,ho] using h
  · intro h
    obtain ⟨d,ho,hd⟩ := incident_owner D' V' hb hex hvmem none p hp h
    exact ⟨d,hd,ho⟩

theorem degree_interior_le (p : Plane) (hp : ¬ onExterior D' p) :
    degree D' p ≤ Fintype.card A := by
  classical
  letI : Fintype {d : Occurrence n' s' // D'.start d = p} := Fintype.ofFinite _
  let f : {d : Occurrence n' s' // D'.start d = p} → {i : Option A // i ≠ none} :=
    fun d => ⟨d.val.1,fun h => hp ⟨d.val,d.property,h⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact same_start_owner D' _ _ (a.property.trans b.property.symm) (congrArg Subtype.val hab)
  have hle := Fintype.card_le_of_injective f hf
  have hcard := ReducedIncidence.root_card (none : Option A)
  rw [Fintype.card_option] at hcard
  rw [degree_eq_card,Nat.card_eq_fintype_card]
  omega

/-- b counts ports, including both endpoints of internal edges between
exterior vertices. q counts interior trivalent vertices only. -/
def bCount (V' : Finset Plane) : ℕ := by
  classical
  exact ∑ p : ↥V', if onExterior D' p.val then ports D' p.val else 0

def qCount (V' : Finset Plane) : ℕ := by
  classical
  exact ∑ p : ↥V', if ¬ onExterior D' p.val ∧ degree D' p.val = 3 then 1 else 0

theorem split_surplus (V' : Finset Plane)
    (hrange : Set.range D'.start = (V' : Set Plane))
    (hthree : Fintype.card A = 3) :
    (∑ p : ↥V', (degree D' p.val - 2)) = bCount D' V' + qCount D' V' := by
  classical
  have h (p : ↥V') :
      degree D' p.val - 2 =
        (if onExterior D' p.val then ports D' p.val else 0) +
        (if ¬ onExterior D' p.val ∧ degree D' p.val = 3 then 1 else 0) := by
    by_cases ho : onExterior D' p.val
    · obtain ⟨d,hd,hn⟩ := ho
      have hp := exterior_ports D' p.val d hd hn
      have ho' : onExterior D' p.val := ⟨d,hd,hn⟩
      simp [ho',hp]
    · have hp : p.val ∈ Set.range D'.start := by rw [hrange]; exact p.property
      obtain ⟨d,hd⟩ := hp
      have hlow := degree_ge_two D' p.val d hd
      have hhigh := degree_interior_le D' p.val ho
      rw [hthree] at hhigh
      by_cases he : degree D' p.val = 3
      · simp [ho,he]
      · have he' : degree D' p.val = 2 := by omega
        simp [ho,he']
  unfold bCount qCount
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => h p)

theorem kernel_count (V' : Finset Plane)
    (hrange : Set.range D'.start = (V' : Set Plane))
    (hthree : Fintype.card A = 3)
    (hsur : (∑ p : ↥V', (degree D' p.val - 2)) + 2 = 2 * Fintype.card A) :
    bCount D' V' + qCount D' V' = 4 := by
  rw [split_surplus D' V' hrange hthree,hthree] at hsur
  omega

end Exterior

/-- Original-dissection Euler and surplus, on the same graph witness.
All geometric premises are produced by dissection_edge_graph and the
boundary witnesses it returns, not added to SimplePolygon. -/
theorem dissection_euler_surplus {A : Type*} [Fintype A]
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
        (ReducedIncidence.Adj (source D c V hends) (target D c V hends)) a b) ∧
      Fintype.card (Option A) + Fintype.card ↥V = Fintype.card (Edge D c) + 2 ∧
      (∑ p : ↥V, (degree D p.val - 2)) + 2 = 2 * Fintype.card A ∧
      (Fintype.card A = 3 → bCount D V + qCount D V = 4) := by
  classical
  obtain ⟨n,v,s,D,c,V,hends,hn,hv,hb,hs,hex,hvmem,hnv,hrange,hrot,hreach,hoff,hconn⟩ :=
    dissection_edge_graph X P hX hP hcover hdis
  obtain ⟨hc,hreg,_,hpair⟩ := CommonEdgeOwners.withExterior_data X P hX hP hcover hdis
  have hbound (i : Option A) : ProblemStatement.SimpleBoundary (CommonEdgeOwners.withExterior X P i) :=
    ⟨n i,hn i,v i,hv i,hb i,hs i⟩
  let r : ↥V := ⟨v none ⟨0,by have h := hn none; omega⟩, hvmem _ _⟩
  have he := euler D c hnv V hends hn hb hex hvmem hbound hc hreg hpair hrot hreach hoff hconn r none
  have hsur := degree_surplus D c hnv V hends hrange he
  rw [Fintype.card_option] at hsur
  have hsur' : (∑ p : ↥V, (degree D p.val - 2)) + 2 = 2 * Fintype.card A := by omega
  exact ⟨n,v,s,D,c,V,hends,hn,hv,hb,hs,hex,hvmem,hnv,hrange,hrot,hreach,hoff,hconn,he,hsur',
    fun hthree => kernel_count D V hrange hthree hsur'⟩

end
end PolygonDissection.CellKernelCount
