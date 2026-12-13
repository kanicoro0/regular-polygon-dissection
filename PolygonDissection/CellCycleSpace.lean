import PolygonDissection.CellParityTrace

open Set
open scoped BigOperators
namespace PolygonDissection.CellCycleSpace
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness DirectedCells CellIncidence CellEdgeGraph RayParityPlane CellParityTrace
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : DecidableEq I := Classical.decEq I
local instance : Fintype (Occurrence n s) := Fintype.ofFinite _
local instance (D : Data n v s Q) (c : ℝ) : Fintype (Edge D c) := Fintype.ofFinite _

variable (D : Data n v s Q) (c : ℝ)
  (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d))

include hnv in
theorem sum_darts {K : Type*} [AddCommMonoid K] (f : Occurrence n s → K) :
    (∑ d, f d) = ∑ e : Edge D c, (f e.val + f (D.twin e.val)) := by
  rw [← (dartEquiv D c hnv).sum_comp f,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,dartEquiv,Equiv.coe_fn_mk,
    if_true,Bool.false_eq_true,if_false]
  apply Finset.sum_congr rfl
  intro e _
  exact add_comm _ _

def faceWeight (l : I → ZMod 2) (e : Edge D c) : ZMod 2 :=
  l (D.twin e.val).1 - l e.val.1

include hnv in
theorem faceWeight_rep (l : I → ZMod 2) (d : Occurrence n s) :
    faceWeight D c l (rep D c hnv d) = l (D.twin d).1 - l d.1 := by
  classical
  by_cases h : shearX c (D.start d) < shearX c (D.finish d)
  · simp [faceWeight,rep,h]
  · simp [faceWeight,rep,h,D.twin_involutive d,sub_eq_add_neg,
      ZMod.neg_eq_self_mod_two,add_comm]

include hnv in
/-- The reduced graph incidence is exactly the sum over outgoing darts.
The positive representative is the same one used for the ray coordinate. -/
theorem incidence_dart_sum (w : Edge D c → ZMod 2) (p : Plane) :
    (∑ e : Edge D c, w e * ((if D.finish e.val = p then 1 else 0) -
      (if D.start e.val = p then 1 else 0))) =
    ∑ d : Occurrence n s, if D.start d = p then w (rep D c hnv d) else 0 := by
  classical
  rw [sum_darts D c hnv]
  apply Finset.sum_congr rfl
  intro e _
  rw [rep_positive,rep_twin,rep_positive,twin_start]
  split_ifs <;> simp [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,ZModModule.add_self]

include hnv in
theorem face_incidence_zero (l : I → ZMod 2) (p : Plane) :
    (∑ e : Edge D c, faceWeight D c l e * ((if D.finish e.val = p then 1 else 0) -
      (if D.start e.val = p then 1 else 0))) = 0 := by
  classical
  rw [incidence_dart_sum D c hnv]
  simp_rw [faceWeight_rep D c hnv]
  have hrho : (∑ d : Occurrence n s, if D.start d = p then l (D.twin d).1 else 0) =
      ∑ d : Occurrence n s, if D.start d = p then l d.1 else 0 := by
    have h := Equiv.sum_comp D.rho (fun d => if D.start d = p then l d.1 else 0)
    change (∑ d : Occurrence n s, if D.start (D.rho d) = p then l (D.twin d).1 else 0) = _ at h
    simpa only [D.rho_start] using h
  have hsplit : (∑ d : Occurrence n s, if D.start d = p then l (D.twin d).1 - l d.1 else 0) =
      (∑ d : Occurrence n s, if D.start d = p then l (D.twin d).1 else 0) -
      ∑ d : Occurrence n s, if D.start d = p then l d.1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  rw [hsplit,hrho,sub_self]

variable (V : Finset Plane)
  (hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V)

include hnv in
theorem potential_in_kernel (r : ↥V) (i₀ : I) :
    LinearMap.range (ReducedIncidence.potential (K := ZMod 2) i₀
      (fun e : Edge D c => e.val.1) (fun e => (D.twin e.val).1)) ≤
    LinearMap.ker (ReducedIncidence.boundary (K := ZMod 2) r
      (source D c V hends) (target D c V hends)) := by
  classical
  rintro w ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext a
  rw [ReducedIncidence.boundary_apply]
  have h := face_incidence_zero D c hnv (ReducedIncidence.extendZero i₀ x) a.val.val
  simpa only [faceWeight,source,target,Subtype.ext_iff,Pi.zero_apply] using h

include hnv in
theorem potential_range_eq_kernel
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hbound : ∀ i, ProblemStatement.SimpleBoundary (Q i))
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hoff : ∀ e f : Edge D c, f ≠ e →
      edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
        edgeSet (D.start f.val) (D.finish f.val)) (r : ↥V) (i₀ : I) :
    LinearMap.range (ReducedIncidence.potential (K := ZMod 2) i₀
      (fun e : Edge D c => e.val.1) (fun e => (D.twin e.val).1)) =
    LinearMap.ker (ReducedIncidence.boundary (K := ZMod 2) r
      (source D c V hends) (target D c V hends)) :=
  le_antisymm (potential_in_kernel D c hnv V hends r i₀)
    (kernel_in_potential_range D c V hends hb hex hbound hc hreg hdis hoff r i₀)

include hnv in
/-- One rotation orbit at each vertex and primal reachability propagate
edgewise face-label equality. No second graph or reachability construction
on faces is required. -/
theorem face_labels_constant {L : Type*} (l : I → L)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b)
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (hedge : ∀ e : Edge D c, l e.val.1 = l (D.twin e.val).1) (i₀ i : I) : l i = l i₀ := by
  classical
  have htwin (d : Occurrence n s) : l d.1 = l (D.twin d).1 := by
    have h := hedge (rep D c hnv d)
    by_cases hp : shearX c (D.start d) < shearX c (D.finish d)
    · simpa only [rep,dif_pos hp] using h
    · simpa only [rep,dif_neg hp,D.twin_involutive d] using h.symm
  have hsame (a b : Occurrence n s) (he : D.start a = D.start b) : l a.1 = l b.1 := by
    have hstep (d : Occurrence n s) : l (D.rho d).1 = l d.1 := (htwin d).symm
    have hiter (m : ℕ) : l (((D.rho : Occurrence n s → Occurrence n s)^[m]) a).1 = l a.1 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',hstep]; exact ih
    obtain ⟨m,hm⟩ := hrot a b he
    exact (hm ▸ hiter m).symm
  have hall (a b : Occurrence n s) : l b.1 = l a.1 := by
    have lift (p q : Plane) (h : Relation.ReflTransGen
        (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q) p q)
        (initial : ∀ d, D.start d = p → l d.1 = l a.1) :
        ∀ d, D.start d = q → l d.1 = l a.1 := by
      induction h with
      | refl => exact initial
      | @tail q z _ hstep ih =>
        obtain ⟨d,hd,hf⟩ := hstep
        intro e he
        have hp : D.start e = D.start (D.phi d) :=
          he.trans (hf.symm.trans (D.phi_endpoint d).symm)
        exact (hsame e (D.phi d) hp).trans (ih d hd)
    exact lift _ _ (hreach a b) (fun d hd => hsame d a hd) b rfl
  obtain ⟨a⟩ := face_nonempty D V hn hb hex hvmem i₀
  obtain ⟨b⟩ := face_nonempty D V hn hb hex hvmem i
  exact hall ⟨i₀,a⟩ ⟨i,b⟩

end
end PolygonDissection.CellCycleSpace
