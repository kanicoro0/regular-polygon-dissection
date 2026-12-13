import PolygonDissection.CellProjectedAreaReadout
import PolygonDissection.LeafRawPlacement
import PolygonDissection.LeafTrueRunSegments

/-! A first-stop run has one direction before and after projection
when its first raw dart has a direction over the smaller field.
The two real scale factors are projected separately. -/
namespace PolygonDissection.LeafProjectedArea

open ProblemStatement OrientedArea CellOwnerWitness LeafRawPlacement LeafRigidCorners
open GeometricSubdivision CellFaceOrder CellKernelIntervals DirectedCells
open CellProjectedAreaReadout
open scoped BigOperators Classical
noncomputable section

variable (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K)

def project (p : Plane) : Point K := (ℓ p.1, ℓ p.2)

theorem project_delta (p q : Plane) (v : Point K) (t : ℝ)
    (hx : q.1 - p.1 = (v.1 : ℝ) * t) (hy : q.2 - p.2 = (v.2 : ℝ) * t) :
    delta (project K ℓ q) (project K ℓ p) = (v.1 * ℓ t, v.2 * ℓ t) := by
  have h (x : K) : ℓ ((x : ℝ) * t) = x * ℓ t := by
    change ℓ (x • t) = x • ℓ t
    exact map_smul ℓ x t
  apply Prod.ext
  · change ℓ q.1 - ℓ p.1 = v.1 * ℓ t
    rw [← map_sub, hx, h]
  · change ℓ q.2 - ℓ p.2 = v.2 * ℓ t
    rw [← map_sub, hy, h]

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

local notation "R" => (fun i p => trueCorner (Q i) p)

/-- A closed raw face cannot be one straight run. This gives a
true-corner stop for every owner, including the exterior. -/
theorem true_owner_hits (i : Option A) :
    ∃ d : FaceCell (w.s i), trueCorner (Q i) (w.data.start ⟨i,d⟩) := by
  classical
  by_contra hn
  let j : Fin (w.n i) := ⟨0,by have h := w.size i; omega⟩
  have h0 : 0 ∈ w.s i j := (w.exactParams i j 0).mpr
    ⟨by norm_num,by norm_num,by simpa [edgePoint] using w.vertex_mem i j⟩
  have h1 : 1 ∈ w.s i j := (w.exactParams i j 1).mpr
    ⟨by norm_num,by norm_num,by simpa [edgePoint] using w.vertex_mem i (ProblemStatement.next j)⟩
  obtain ⟨u,hu,v,hv,_,_,hUV,hgap⟩ :=
    GeometricSubdivision.exists_consecutive_cell (w.s i j) h0 h1 0 (by norm_num) (by norm_num)
  let a : FaceCell (w.s i) := ⟨j,⟨(⟨u,hu⟩,⟨v,hv⟩),hUV,hgap⟩⟩
  let last := (w.data.face i).symm a
  obtain ⟨m,hm⟩ := w.data.reaches i a last
  have hrun (d : FaceCell (w.s i)) (k : ℕ) :
      Run w.data (trueCorner (Q i)) ⟨i,d⟩
        ⟨i,((w.data.face i : FaceCell (w.s i) → FaceCell (w.s i))^[k]) d⟩ k := by
    induction k generalizing d with
    | zero => exact Run.single _
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      apply Run.step _ (ih (w.data.face i d))
      rw [← w.data.phi_endpoint ⟨i,d⟩]
      exact fun hh => hn ⟨w.data.face i d,hh⟩
  have he : w.data.start ⟨i,a⟩ = w.data.finish ⟨i,last⟩ := by
    rw [← w.data.phi_endpoint ⟨i,last⟩]
    change w.data.start ⟨i,a⟩ = w.data.start ⟨i,w.data.face i ((w.data.face i).symm a)⟩
    rw [Equiv.apply_symm_apply]
  have hf : Run w.data (trueCorner (Q i)) ⟨i,a⟩ ⟨i,last⟩ m := hm ▸ hrun a m
  exact LeafTrueRunSegments.trueRun_nonreturn w.data w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem (a := ⟨i,a⟩) (l := ⟨i,last⟩) hf he

theorem true_stop_sum_zero_of_skips
    [Fintype (Occurrence w.n w.s)]
    (hdir : ∀ a : Occurrence w.n w.s, ¬ R (w.data.phi a).1 (w.data.start (w.data.phi a)) → ∃ v : Point K, ∃ t : ℝ,
      (w.data.finish a).1 - (w.data.start a).1 = (v.1 : ℝ) * t ∧
      (w.data.finish a).2 - (w.data.start a).2 = (v.2 : ℝ) * t) :
    (∑ a : Occurrence w.n w.s, if trueCorner (Q a.1) (w.data.start a) then
      wedge (project K ℓ (w.data.start a)) (project K ℓ (firstFinish w.data R (true_owner_hits w) a)) else 0) = 0 := by
  apply first_stop_sum_zero w.data R (true_owner_hits w) (project K ℓ)
  intro a hskip
  obtain ⟨v,t,hx,hy⟩ := hdir a hskip
  obtain ⟨k,hr,_⟩ := first_spec w.data R (true_owner_hits w) a
  obtain ⟨c,_,hcx,hcy,_,_⟩ := LeafTrueRunSegments.trueRun_chord
    w.data w.vertices w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem
    a.1 hr rfl
  have hLong := project_delta K ℓ (w.data.start a) (firstFinish w.data R (true_owner_hits w) a) v (c*t)
    (by change (w.data.finish (firstLast w.data R (true_owner_hits w) a)).1 - (w.data.start a).1 = _
        rw [hcx,hx]; ring)
    (by change (w.data.finish (firstLast w.data R (true_owner_hits w) a)).2 - (w.data.start a).2 = _
        rw [hcy,hy]; ring)
  rw [w.data.phi_endpoint, hLong, project_delta K ℓ _ _ v t hx hy]
  unfold wedge
  dsimp only
  ring

theorem true_stop_sum_zero
    [Fintype (Occurrence w.n w.s)]
    (hdir : ∀ a : Occurrence w.n w.s, ∃ v : Point K, ∃ t : ℝ,
      (w.data.finish a).1 - (w.data.start a).1 = (v.1 : ℝ) * t ∧
      (w.data.finish a).2 - (w.data.start a).2 = (v.2 : ℝ) * t) :
    (∑ a : Occurrence w.n w.s, if trueCorner (Q a.1) (w.data.start a) then
      wedge (project K ℓ (w.data.start a)) (project K ℓ (firstFinish w.data R (true_owner_hits w) a)) else 0) = 0 :=
  true_stop_sum_zero_of_skips K ℓ w (fun a _ => hdir a)

/-- No choice of clockwise orientation is needed for nonzero
triangle area. Every fixed-point-free order of its three stops
has the same nonzero magnitude up to sign. -/
theorem three_stop_sum_ne_zero {F : Type*} [Field F]
    (perm : Equiv.Perm (Fin 3)) (hfix : ∀ i, perm i ≠ i)
    (p : Fin 3 → Point F) (hzero : p 0 = (0,0))
    (hdet : wedge (p 1) (p 2) ≠ 0) :
    (∑ i, wedge (p i) (p (perm i))) ≠ 0 := by
  have h01 : perm 0 ≠ perm 1 := perm.injective.ne (by decide)
  have h02 : perm 0 ≠ perm 2 := perm.injective.ne (by decide)
  have h12 : perm 1 ≠ perm 2 := perm.injective.ne (by decide)
  have h0 := hfix 0
  have h1 := hfix 1
  have h2 := hfix 2
  have hb0 := (perm 0).isLt
  have hb1 := (perm 1).isLt
  have hb2 := (perm 2).isLt
  have horder : (perm 0 = 1 ∧ perm 1 = 2 ∧ perm 2 = 0) ∨
      (perm 0 = 2 ∧ perm 2 = 1 ∧ perm 1 = 0) := by
    simp only [Fin.ext_iff] at h01 h02 h12 h0 h1 h2 ⊢
    norm_num at h0 h1 h2 ⊢
    omega
  have hl (q : Point F) : wedge (p 0) q = 0 := by rw [hzero]; simp [wedge]
  have hr (q : Point F) : wedge q (p 0) = 0 := by rw [hzero]; simp [wedge]
  rcases horder with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · simpa only [Fin.sum_univ_three, ha,hb,hc,hl,hr,zero_add,add_zero] using hdet
  · rw [Fin.sum_univ_three,ha,hb,hc,hl,hr,zero_add,zero_add,wedge_swap]
    exact neg_ne_zero.mpr hdet

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.true_owner_hits
#print axioms PolygonDissection.LeafProjectedArea.true_stop_sum_zero
#print axioms PolygonDissection.LeafProjectedArea.three_stop_sum_ne_zero
