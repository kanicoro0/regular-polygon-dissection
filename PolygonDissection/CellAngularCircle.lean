import PolygonDissection.CellAngularFiber
import PolygonDissection.CellEdgeGraph

/-! A small circle realizes every finite angular key of an actual
vertex fiber. Only the two-cell neighborhood (already provided by
LeafIncidentRays) is passed as an interface. Draft pending build. -/
namespace PolygonDissection.CellAngularCircle
open Set AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder CellOrientation DirectedCells
open CellIncidence CellEdgeGraph CellAngleArc CellAngularFiber DirectedAngle
noncomputable section
open scoped BigOperators

def circlePoint (p : Plane) (u : ℂ) (r t : ℝ) : Plane :=
  (p.1+r*Real.cos (Complex.arg u+t),p.2+r*Real.sin (Complex.arg u+t))

theorem circle_continuous (p : Plane) (u : ℂ) (r : ℝ) :
    Continuous (circlePoint p u r) :=
  (continuous_const.add (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.add continuous_id)))).prodMk
  (continuous_const.add (continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.add continuous_id))))

theorem circle_dist_le (p : Plane) (u : ℂ) (r t : ℝ) (hr : 0<r) :
    dist (circlePoint p u r t) p≤r := by
  rw [Prod.dist_eq]
  apply max_le
  · rw [Real.dist_eq]
    change |p.1+r*Real.cos (Complex.arg u+t)-p.1|≤r
    rw [show p.1+r*Real.cos (Complex.arg u+t)-p.1 =
      r*Real.cos (Complex.arg u+t) by ring,abs_mul,abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hr.le
  · rw [Real.dist_eq]
    change |p.2+r*Real.sin (Complex.arg u+t)-p.2|≤r
    rw [show p.2+r*Real.sin (Complex.arg u+t)-p.2 =
      r*Real.sin (Complex.arg u+t) by ring,abs_mul,abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hr.le

/-- Adding a positive turn to the initial argument has the same
phase as the final ray. -/
theorem turn_phase_add (u v : ℂ) :
    ((Complex.arg u+turn u v : ℝ) : Real.Angle)=Complex.arg v := by
  rw [Real.Angle.coe_add,turn_coe]
  abel

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane} (D : Data n v s Q)

/-- The circular sample at a ray's angle is exactly its positive
radial parameter r / norm(ray). -/
theorem circle_sample (p : Plane) (d e : Fiber D p) (r : ℝ) :
    circlePoint p (ray D d.val) r (turn (ray D d.val) (ray D e.val)) =
      edgePoint p (D.finish e.val) (r/‖ray D e.val‖) := by
  have hphase := turn_phase_add (ray D d.val) (ray D e.val)
  have hc := congrArg Real.Angle.cos hphase
  have hs := congrArg Real.Angle.sin hphase
  simp only [Real.Angle.cos_coe] at hc
  simp only [Real.Angle.sin_coe] at hs
  have hn : ‖ray D e.val‖≠0 := norm_ne_zero_iff.mpr (ray_ne D e.val)
  have hcos := Complex.norm_mul_cos_arg (ray D e.val)
  have hsin := Complex.norm_mul_sin_arg (ray D e.val)
  change ‖ray D e.val‖*Real.cos (Complex.arg (ray D e.val)) =
    (D.finish e.val).1-(D.start e.val).1 at hcos
  change ‖ray D e.val‖*Real.sin (Complex.arg (ray D e.val)) =
    (D.finish e.val).2-(D.start e.val).2 at hsin
  rw [e.property] at hcos hsin
  apply Prod.ext
  · change p.1+r*Real.cos (Complex.arg (ray D d.val)+turn (ray D d.val) (ray D e.val)) =
      p.1+r/‖ray D e.val‖*((D.finish e.val).1-p.1)
    rw [hc,← hcos]
    rw [← mul_assoc,div_mul_cancel₀ _ hn]
  · change p.2+r*Real.sin (Complex.arg (ray D d.val)+turn (ray D d.val) (ray D e.val)) =
      p.2+r/‖ray D e.val‖*((D.finish e.val).2-p.2)
    rw [hs,← hsin]
    rw [← mul_assoc,div_mul_cancel₀ _ hn]

/-- Conversely a circle point lying on a closed outgoing segment
has precisely the angle of that ray. Its segment parameter cannot
be zero, because the radius is positive. -/
theorem circle_hit_angle (p : Plane) (d e : Fiber D p)
    (r t : ℝ) (hr : 0<r) (ht : 0≤t ∧ t<2*Real.pi)
    (h : circlePoint p (ray D d.val) r t∈occurrenceSet v s e.val) :
    t=turn (ray D d.val) (ray D e.val) := by
  rw [occurrence_support D e.val,e.property] at h
  obtain ⟨a,ha,he⟩ := h
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change p.1+a*((D.finish e.val).1-p.1) =
    p.1+r*Real.cos (Complex.arg (ray D d.val)+t) at hx
  change p.2+a*((D.finish e.val).2-p.2) =
    p.2+r*Real.sin (Complex.arg (ray D d.val)+t) at hy
  have hap : 0<a := by
    by_contra hn
    have hzero : a=0 := le_antisymm (le_of_not_gt hn) ha.1
    rw [hzero,zero_mul] at hx hy
    have hc : Real.cos (Complex.arg (ray D d.val)+t)=0 := by
      have hmul : r*Real.cos (Complex.arg (ray D d.val)+t)=0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hr.ne'
    have hs : Real.sin (Complex.arg (ray D d.val)+t)=0 := by
      have hmul : r*Real.sin (Complex.arg (ray D d.val)+t)=0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hr.ne'
    have htrig := Real.cos_sq_add_sin_sq (Complex.arg (ray D d.val)+t)
    rw [hc,hs] at htrig
    norm_num at htrig
  have hcomplex : (a:ℂ)*ray D e.val = (r:ℂ)*
      ((Real.cos (Complex.arg (ray D d.val)+t):ℂ)+
        (Real.sin (Complex.arg (ray D d.val)+t):ℂ)*Complex.I) := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,zero_add,add_zero,sub_zero,mul_one]
      change a*((D.finish e.val).1-(D.start e.val).1)=_
      rw [e.property]
      linarith only [hx]
    · simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,zero_add,add_zero,sub_zero,mul_one]
      change a*((D.finish e.val).2-(D.start e.val).2)=_
      rw [e.property]
      linarith only [hy]
  have harg := congrArg (fun z : ℂ => (Complex.arg z : Real.Angle)) hcomplex
  dsimp only at harg
  rw [Complex.arg_real_mul _ hap] at harg
  have harg' := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr
    ((Complex.arg (ray D d.val)+t : ℝ) : Real.Angle)
  simp only [Real.Angle.cos_coe,Real.Angle.sin_coe] at harg'
  rw [harg',Real.Angle.coe_add] at harg
  apply eq_of_phase ht (turn_range _ _)
  rw [turn_coe]
  apply eq_sub_of_add_eq
  rw [add_comm]
  exact harg.symm

/-- The small positive-angle sample is strictly to the left of the
initial directed segment. -/
theorem circle_left (p : Plane) (d : Fiber D p) (r t : ℝ)
    (hr : 0<r) (ht : 0<t) (htpi : t<Real.pi) :
    0<signedLine p (D.finish d.val) (circlePoint p (ray D d.val) r t) := by
  have hc := Complex.norm_mul_cos_arg (ray D d.val)
  have hs := Complex.norm_mul_sin_arg (ray D d.val)
  change ‖ray D d.val‖*Real.cos (Complex.arg (ray D d.val)) =
    (D.finish d.val).1-(D.start d.val).1 at hc
  change ‖ray D d.val‖*Real.sin (Complex.arg (ray D d.val)) =
    (D.finish d.val).2-(D.start d.val).2 at hs
  rw [d.property] at hc hs
  have he : signedLine p (D.finish d.val) (circlePoint p (ray D d.val) r t) =
      r*‖ray D d.val‖*Real.sin t := by
    unfold signedLine det circlePoint
    dsimp only
    rw [← hc,← hs,Real.sin_add,Real.cos_add]
    have htrig := Real.cos_sq_add_sin_sq (Complex.arg (ray D d.val))
    calc
      _ = r*‖ray D d.val‖*Real.sin t *
        (Real.cos (Complex.arg (ray D d.val))^2+Real.sin (Complex.arg (ray D d.val))^2) := by ring
      _ = _ := by rw [htrig,mul_one]
  rw [he]
  exact mul_pos (mul_pos hr (norm_pos_iff.mpr (ray_ne D d.val)))
    (Real.sin_pos_of_pos_of_lt_pi ht htpi)

/-- The actual owner's open arc contains no other ray. The neighborhood
interface concerns only its two incident raw cells; it is supplied by
LeafIncidentRays on the same D. This is the last geometric premise of
the finite local angle sum. -/
theorem no_skip (p : Plane) [Fintype (Fiber D p)]
    (hinj : Function.Injective (angleKey D p))
    (hleft : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hc : ∀ i, IsClosed (Q i))
    (hnear : ∀ d : Fiber D p, ∃ U : Set Plane, IsOpen U ∧ p∈U ∧
      ∀ x∈U, x∈frontier (Q d.val.1) →
        x∈occurrenceSet v s d.val ∨ x∈occurrenceSet v s (ccw D p d).val)
    (havoid : ∀ i x, x∈interior (Q i) → ∀ d : Occurrence n s,
      x∉occurrenceSet v s d)
    (d e : Fiber D p) :
    ¬ (0<turn (ray D d.val) (ray D e.val) ∧
      turn (ray D d.val) (ray D e.val)<sectorAngle D p d) := by
  intro h
  classical
  let δ := sectorAngle D p d
  have hδ : 0<δ := turn_pos_of_different_rays (fun he =>
    ccw_ne D p d (hinj he.symm))
  have hδr : δ<2*Real.pi := (turn_range _ _).2
  obtain ⟨U,hU,hp,hlocal⟩ := hnear d
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun x : Fiber D p => ‖ray D x.val‖) ⟨d,Finset.mem_univ d⟩
  let r := min ε ‖ray D m.val‖/2
  have hr : 0<r := half_pos (lt_min hε (norm_pos_iff.mpr (ray_ne D m.val)))
  have hre : r<ε := by
    have he := min_le_left ε ‖ray D m.val‖
    dsimp [r]
    linarith
  have hray (x : Fiber D p) : r<‖ray D x.val‖ := by
    have hm' := hm x (Finset.mem_univ x)
    have hmin := min_le_right ε ‖ray D m.val‖
    have hpos := norm_pos_iff.mpr (ray_ne D m.val)
    dsimp [r]
    linarith
  let γ := circlePoint p (ray D d.val) r
  have hγU (t : ℝ) : γ t∈U := hball
    (Metric.mem_ball.mpr (lt_of_le_of_lt (circle_dist_le p _ r t hr) hre))
  have hγ0 : γ 0=edgePoint p (D.finish d.val) (r/‖ray D d.val‖) := by
    have hzero : turn (ray D d.val) (ray D d.val)=0 :=
      (turn_zero_iff _ _).mpr rfl
    simpa only [γ,hzero] using circle_sample D p d d r
  have hl := hleft d.val (r/‖ray D d.val‖)
    (div_pos hr (norm_pos_iff.mpr (ray_ne D d.val)))
    ((div_lt_one (norm_pos_iff.mpr (ray_ne D d.val))).mpr (hray d))
  rw [d.property,← hγ0] at hl
  have hfront (t : ℝ) (ht : 0<t) (htδ : t<δ) :
      γ t∉frontier (Q d.val.1) := by
    intro hf
    rcases hlocal _ (hγU t) hf with he|he
    · have hz := circle_hit_angle D p d d r t hr ⟨ht.le,lt_trans htδ hδr⟩ he
      rw [(turn_zero_iff _ _).mpr rfl] at hz
      linarith
    · have hz := circle_hit_angle D p d (ccw D p d) r t hr
        ⟨ht.le,lt_trans htδ hδr⟩ he
      change t=δ at hz
      linarith
  have hin := arc_inside (Q d.val.1) p (D.finish d.val) γ δ
    (hc _) (circle_continuous p _ r) hδ hl hfront
    (fun t ht _ ht1 => circle_left D p d r t hr ht
      (lt_trans ht1 (by linarith [Real.two_le_pi])))
  have hmem : γ (turn (ray D d.val) (ray D e.val))∈occurrenceSet v s e.val := by
    rw [show γ (turn (ray D d.val) (ray D e.val)) =
      edgePoint p (D.finish e.val) (r/‖ray D e.val‖) from circle_sample D p d e r,
      occurrence_support D e.val,e.property]
    exact ⟨_,⟨(div_pos hr (norm_pos_iff.mpr (ray_ne D e.val))).le,
      ((div_lt_one (norm_pos_iff.mpr (ray_ne D e.val))).mpr (hray e)).le⟩,rfl⟩
  exact havoid _ _ (hin _ h.1 h.2) e.val hmem

theorem ccw_twin_prev (p : Plane) (d : Fiber D p) :
    (ccw D p d).val=D.twin (D.phi.symm d.val) := rfl

/-- The two-cell local-neighborhood theorem on the original face
transports to the outgoing fiber without reselecting its witness. -/
theorem near_to_fiber (p : Plane)
    (hnear : ∀ d : Occurrence n s, ∃ U : Set Plane, IsOpen U ∧ D.start d∈U ∧
      ∀ x∈U, x∈frontier (Q d.1) →
        x∈occurrenceSet v s d ∨ x∈occurrenceSet v s (D.phi.symm d)) :
    ∀ d : Fiber D p, ∃ U : Set Plane, IsOpen U ∧ p∈U ∧
      ∀ x∈U, x∈frontier (Q d.val.1) →
        x∈occurrenceSet v s d.val ∨ x∈occurrenceSet v s (ccw D p d).val := by
  intro d
  obtain ⟨U,hU,hp,h⟩ := hnear d.val
  rw [d.property] at hp
  refine ⟨U,hU,hp,?_⟩
  intro x hx hf
  rw [ccw_twin_prev,D.twin_cell]
  exact h x hx hf


/-- Composed numerical local sum on the same raw vertex fiber.
The only geometric interface not discharged inside this module is
the two-cell neighborhood on the original face. -/
theorem actual_fiber_angle_sum (p : Plane) [Fintype (Fiber D p)] [Nonempty (Fiber D p)]
    (hleft : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hc : ∀ i, IsClosed (Q i))
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hnear : ∀ d : Occurrence n s, ∃ U : Set Plane, IsOpen U ∧ D.start d∈U ∧
      ∀ x∈U, x∈frontier (Q d.1) →
        x∈occurrenceSet v s d ∨ x∈occurrenceSet v s (D.phi.symm d))
    (havoid : ∀ i x, x∈interior (Q i) → ∀ d : Occurrence n s,
      x∉occurrenceSet v s d) :
    (∑ d : Fiber D p, sectorAngle D p d)=2*Real.pi := by
  have hi : Function.Injective (angleKey D p) :=
    arg_injective_at_vertex D hleft hdis p
  exact local_angle_sum D p hi
    (no_skip D p hi hleft hc (near_to_fiber D p hnear) havoid)

end
end PolygonDissection.CellAngularCircle
