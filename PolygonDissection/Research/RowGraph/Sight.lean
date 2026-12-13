import PolygonDissection.Research.RowGraph.VisualAngle
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.LocallyConstant.Basic

/-! # Separation by a polygonal chain with an exposed edge

A second use of visual-angle reciprocity. The sum of visual angles
is unchanged along any viewing segment disjoint from the trace.
It changes across a single isolated point, even if the rest of
the chain self-intersects or consists of several circuits.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open DirectedAngle Finset Set Filter
open scoped Classical BigOperators Real ComplexConjugate Topology
noncomputable section
variable {a b x y : ℂ}

theorem swing_product {u v : ℂ} (h : u ≠ 0) (k : v ≠ 0) :
    swing u v = (conj u * v).arg := by
  rw [← swing_mul ((map_ne_zero (starRingEnd ℂ)).mpr h) h k,← Complex.normSq_eq_conj_mul_self]
  have e : (↑(Complex.normSq u) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg
    (Complex.normSq_nonneg _)
  rw [swing_arg (by exact_mod_cast (Complex.normSq_pos.mpr h).ne'),e,sub_zero]
  · rw [e,sub_zero]; exact (Complex.arg_mem_Ioc _).1
  rw [e,sub_zero]; exact (Complex.arg_mem_Ioc _).2

/-- An oriented crossing breaks the reciprocity identity. -/
theorem crossing_reciprocity {a b x y : ℂ} (u : 0 < (conj (a-x)*(b-x)).im)
    (v : (conj (a-y)*(b-y)).im < 0) (w : (conj (x-a)*(y-a)).im < 0)
    (z : 0 < (conj (x-b)*(y-b)).im) :
    visual x a b - visual y a b ≠ visual a x y - visual b x y := by
  have p := mul_ne_zero_iff.mp (show conj (a-x)*(b-x) ≠ 0 by intro e; rw [e,Complex.zero_im] at u; exact lt_irrefl _ u)
  have q := mul_ne_zero_iff.mp (show conj (a-y)*(b-y) ≠ 0 by intro e; rw [e,Complex.zero_im] at v; exact lt_irrefl _ v)
  have ax : a-x ≠ 0 := by intro h; exact p.1 (by rw [h,map_zero])
  have ay : a-y ≠ 0 := by intro h; exact q.1 (by rw [h,map_zero])
  have rev {s t : ℂ} (m : s-t ≠ 0) : t-s ≠ 0 := by rwa [← neg_sub,neg_ne_zero]
  simp only [visual,swing_product ax p.2,swing_product ay q.2,swing_product (rev ax) (rev ay),
    swing_product (rev p.2) (rev q.2)]
  linarith only [Complex.arg_neg_iff.mpr v,Complex.arg_neg_iff.mpr w,
    Complex.arg_nonneg_iff.mpr u.le,Complex.arg_nonneg_iff.mpr z.le]

variable {I : Type*} [Fintype I] (σ : Equiv.Perm I) (p : I → ℂ)

def view (x : ℂ) := ∑ i, visual x (p i) (p (σ i))

def defect (x y : ℂ) (i : I) :=
  visual x (p i) (p (σ i)) - visual y (p i) (p (σ i)) -
    (visual (p i) x y - visual (p (σ i)) x y)

theorem view_change (x y : ℂ) :
    ∑ i, defect σ p x y i = view σ p x - view σ p y := by
  unfold defect view
  simp only [sum_sub_distrib,Equiv.sum_comp σ (fun a => visual (p a) x y),sub_self,sub_zero]

def trace := ⋃ i, segment ℝ (p i) (p (σ i))

theorem view_near (x : ℂ) (hx : x ∈ (trace σ p)ᶜ) :
    ∃ r > (0:ℝ), ∀ y ∈ Metric.ball x r, view σ p y = view σ p x := by
  have o : IsOpen (trace σ p)ᶜ :=
    (isClosed_iUnion_of_finite (fun i => (compact (p i) (p (σ i))).isClosed)).isOpen_compl
  obtain ⟨r,g,h⟩ := Metric.isOpen_iff.mp o x hx
  refine ⟨r,g,fun y m => sub_eq_zero.mp ?_⟩
  rw [← view_change]
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr
  have subset : segment ℝ y x ⊆ Metric.ball x r := (convex_ball x r).segment_subset m
    (Metric.mem_ball_self g)
  exact reciprocity (Set.disjoint_left.mpr fun _ a b =>
    h (subset a) (mem_iUnion.mpr ⟨i,b⟩))

theorem view_constant : IsLocallyConstant (fun x : ↥((trace σ p)ᶜ) => view σ p x.val) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨r,g,h⟩ := view_near σ p x.val x.property
  let A : Set ↥((trace σ p)ᶜ) := (fun y => y.val) ⁻¹' Metric.ball x.val r
  have m : x ∈ A := by
    change x.val ∈ Metric.ball x.val r
    exact Metric.mem_ball_self g
  exact ⟨A,Metric.isOpen_ball.preimage continuous_subtype_val,m,fun y => h y.val⟩

private theorem cut_side (x y a b : ℂ)
    (d : 0 < (conj (a-x)*(b-x)).im)
    (e : (conj (a-y)*(b-y)).im < 0) :
    x ∉ segment ℝ a b ∧ y ∉ segment ℝ a b := by
  have line {w} (h : w ∈ segment ℝ a b) : (conj (a-w)*(b-w)).im = 0 := by
    rw [segment_eq_image] at h
    obtain ⟨t,_,rfl⟩ := h
    simp
    ring
  exact ⟨fun h => d.ne' (line h),fun h => e.ne (line h)⟩

/-- Separation needs just one point in the open part of one side
not covered by another side. No injectivity or simplicity hypotheses
on the rest of the drawing are required. -/
theorem exposed (i : I) (ne : p i ≠ p (σ i)) {c : ℂ}
    (m : c ∈ openSegment ℝ (p i) (p (σ i)))
    (iso : ∀ j, j ≠ i → c ∉ segment ℝ (p j) (p (σ j))) :
    ¬ IsPreconnected (trace σ p)ᶜ := by
  intro conn
  letI := isPreconnected_iff_preconnectedSpace.mp conn
  let a := p i
  let b := p (σ i)
  let U := (⋃ j : {j // j ≠ i}, segment ℝ (p j.val) (p (σ j.val)))ᶜ
  have op : IsOpen U :=
    (isClosed_iUnion_of_finite (fun j : {j // j ≠ i} => (compact (p j.val)
      (p (σ j.val))).isClosed)).isOpen_compl
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp op c (by
    intro h
    obtain ⟨j,h⟩ := mem_iUnion.mp h
    exact iso j.val j.property h)
  let u := Complex.I * (b-a)
  have close (l : ℂ) :
      ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), c + t • l ∈ Metric.ball c r := by
    exact (show Continuous (fun t : ℝ => c + t • l) by fun_prop).continuousWithinAt.eventually
      (Metric.isOpen_ball.eventually_mem (by simpa [Metric.mem_ball] using rp))
  obtain ⟨t,xm,ym,(tp : 0 < t)⟩ := ((close u).and ((close (-u)).and
    (self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t ∈ Set.Ioi 0))).exists
  let x := c + t • u
  let y := c + t • (-u)
  have pos := mul_pos tp (Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm ne)))
  have cross :
      0 < (conj (a-x)*(b-x)).im ∧ (conj (a-y)*(b-y)).im < 0 ∧
      (conj (x-a)*(y-a)).im < 0 ∧ 0 < (conj (x-b)*(y-b)).im := by
    change 0 < t * Complex.normSq (b-a) at pos
    obtain ⟨l,s,gl,gs,sum,k⟩ := m
    have K : c = (1-s) • a + s • b := by rw [show 1-s = l by linarith];exact k.symm
    have L := mul_pos (sub_pos.mpr (show s < 1 by linarith)) pos
    have R := mul_pos gs pos
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    simp [x,y,K,u,Complex.normSq_apply] at pos L R ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [pos,L,R]
  obtain ⟨dx,dy⟩ := cut_side _ _ _ _ cross.1 cross.2.1
  have off {z} (m : z ∈ Metric.ball c r) (d : z ∉ segment ℝ a b) : z ∈ (trace σ p)ᶜ := by
    intro h
    obtain ⟨j,s⟩ := mem_iUnion.mp h
    by_cases e : j = i
    · subst j
      exact d s
    exact sub m (mem_iUnion.mpr ⟨⟨j,e⟩,s⟩)
  have eq : view σ p x = view σ p y :=
    (view_constant σ p).apply_eq_of_preconnectedSpace ⟨x,off xm dx⟩ ⟨y,off ym dy⟩
  have zero := (view_change σ p x y).trans (sub_eq_zero.mpr eq)
  rw [Finset.sum_eq_single_of_mem i (mem_univ _) ?_] at zero
  · exact crossing_reciprocity cross.1 cross.2.1 cross.2.2.1 cross.2.2.2 (sub_eq_zero.mp zero)
  intro j _ h
  have path : segment ℝ x y ⊆ U := ((convex_ball c r).segment_subset xm ym).trans sub
  exact sub_eq_zero.mpr (reciprocity (disjoint_left.mpr fun _ g z =>
    path g (mem_iUnion.mpr ⟨⟨j,h⟩,z⟩)))

end
end PolygonDissection.Research.RowGraph.Secant
