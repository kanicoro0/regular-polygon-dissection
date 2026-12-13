import PolygonDissection.Research.RowGraph.CornerShift
import PolygonDissection.CellAngularCircle

/-! # Local angular sectors at a boundary point

Only one oriented radial edge and local containment of the frontier
in two segments are needed. The region need not be closed, convex,
regular or bounded. Neither edge needs to be maximal.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open CellAngularCircle CellOrientation EndpointGeometry GeometricSubdivision
open DirectedAngle ProblemStatement LocalPolygonGeometry Set Filter Aligned
open scoped Classical Topology Real
noncomputable section

variable {P : Set Plane} {p a b z : Plane} {u : ℂ} {r t : ℝ}

theorem radial_vector (p : Plane) (u : ℂ) (r t : ℝ) :
    vector p (circlePoint p u r t) = (r:ℂ) * Complex.exp (((u.arg + t : ℝ) : ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp only [circlePoint,vector,add_sub_cancel_left,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,add_zero,zero_add,sub_zero]

theorem radial_phase (p : Plane) (u : ℂ) (pos : 0 < r) (t : ℝ) :
    vector p (circlePoint p u r t) ≠ 0 ∧
    (turn u (vector p (circlePoint p u r t)) : Real.Angle) = (t : Real.Angle) := by
  rw [radial_vector]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (Complex.exp_ne_zero _),?_⟩
  have e := Complex.arg_mul_cos_add_sin_mul_I_coe_angle pos ((u.arg + t : ℝ) : Real.Angle)
  simp only [Real.Angle.cos_coe,Real.Angle.sin_coe] at e
  rw [turn_coe,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,e,Real.Angle.coe_add]
  abel

theorem radial_turn (p : Plane) (u : ℂ) (pos : 0 < r) (h : t ∈ Ico 0 (2*π)) :
    vector p (circlePoint p u r t) ≠ 0 ∧ turn u (vector p (circlePoint p u r t)) = t := by
  obtain ⟨q,e⟩ := radial_phase p u pos t
  exact ⟨q,eq_of_phase (turn_range ..) h e⟩

theorem ray_turn (ne : vector p z ≠ 0) (m : z ∈ edgeSet p a) :
    turn u (vector p z) = turn u (vector p a) := by
  obtain ⟨s,hs,rfl⟩ := m
  rw [vector_edgePoint] at ne ⊢
  have pos : 0 < s := hs.1.lt_of_ne (by rintro e; simp [← e] at ne)
  simp only [turn,Complex.arg_real_mul _ pos]

theorem radial_start (pa : p ≠ a) (r : ℝ) :
    circlePoint p (vector p a) r 0 = edgePoint p a (r / ‖vector p a‖) := by
  apply vector_inj p
  rw [radial_vector,vector_edgePoint,add_zero,Complex.ofReal_div]
  conv_rhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I (vector p a)]
  rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (vector_ne pa)))]

theorem radial_follow (p : Plane) (u v : ℂ) (r t : ℝ) :
    circlePoint p u r (turn u v + t) = circlePoint p v r t := by
  have e : ((u.arg + (turn u v + t) : ℝ) : Real.Angle) = ((v.arg + t : ℝ) : Real.Angle) := by
    rw [← add_assoc,Real.Angle.coe_add,turn_phase_add,Real.Angle.coe_add]
  have x := congrArg Real.Angle.cos e
  have y := congrArg Real.Angle.sin e
  simp only [Real.Angle.cos_coe,Real.Angle.sin_coe] at x y
  rw [circlePoint,circlePoint,x,y]

theorem radial_finish (p : Plane) (u v : ℂ) (r : ℝ) :
    circlePoint p u r (turn u v) = circlePoint p v r 0 := by
  simpa using radial_follow p u v r 0

/-- Both banks supply angular germs, with opposite senses of rotation.
Choose the radius first, then the angle. There is no assumption on
the rest of the boundary or on the second edge of the sector. -/
theorem Bank.sweep {l : Bool} (bank : Bank P p a l) (pa : p ≠ a) :
    ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0),
      circlePoint p (vector p a) r (if l then t else -t) ∈ P := by
  let u := vector p a
  have un : 0 < ‖u‖ := norm_pos_iff.mpr (vector_ne pa)
  filter_upwards [Ioo_mem_nhdsGT un] with r ⟨hr,short⟩
  have d := bank _ (inside_point _ (div_pos hr un) ((div_lt_one un).mpr short))
  unfold HalfGerm at d
  rw [← radial_start pa] at d
  have c : Continuous (fun t => circlePoint p u r (if l then t else -t)) := by
    cases l
    · exact (circle_continuous ..).comp continuous_neg
    exact circle_continuous ..
  have e := c.continuousWithinAt (x := 0) (s := Ioi 0)
  have m := e.eventually (p := fun z => z ∈ flank p a l → z ∈ P) (by simpa using d)
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos,m] with t ⟨ht,k⟩ i
  let s := if l then t else -t
  have y : signedLine p a (circlePoint p u r s) =
      ‖u‖ * ‖vector p (circlePoint p u r s)‖ * Real.sin s := by
    rw [← show Real.sin (turn u (vector p (circlePoint p u r s))) = Real.sin s
      from congrArg Real.Angle.sin (radial_phase p u hr s).2,turn_det]
    rfl
  apply i
  have pos := mul_pos (mul_pos un (norm_pos_iff.mpr (radial_phase p u hr s).1))
    (Real.sin_pos_of_pos_of_lt_pi ht k)
  change if l then 0 < signedLine p a (circlePoint p u r s) else signedLine p a (circlePoint p u r s) < 0
  rw [y]
  cases l <;> simpa [s] using pos

/-- At each sufficiently small radius the whole open counterclockwise
arc, including the reflex case, lies inside. -/
theorem sector_germ (pa : p ≠ a)
    (near : ∀ᶠ z in nhds p, z ∈ frontier P → z ∈ edgeSet p a ∨ z ∈ edgeSet p b)
    (left : Bank P p a true) :
    ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0),
      ∀ t, 0 < t → t < turn (vector p a) (vector p b) →
        circlePoint p (vector p a) r t ∈ interior P := by
  let u := vector p a
  let δ := turn u (vector p b)
  obtain ⟨η,e,ball⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [Ioo_mem_nhdsGT e,left.sweep pa] with r ⟨hr,small⟩ d
  intro t ht lt
  let γ := circlePoint p u r
  have key (s : ℝ) (h : s ∈ Ioo 0 δ) :=
    radial_turn p u hr (t := s) ⟨h.1.le,h.2.trans (turn_range _ _).2⟩
  have front (s : ℝ) (j : s ∈ Ioo 0 δ) : γ s ∉ frontier P := by
    intro f
    obtain ⟨ne,eq⟩ := key s j
    rcases ball (Metric.mem_ball.mpr ((circle_dist_le p u r s hr).trans_lt small)) f with l|l
    · exact j.1.ne (((turn_zero_iff u u).mpr rfl).symm.trans ((ray_turn ne l).symm.trans eq))
    exact j.2.ne (eq.symm.trans (ray_turn ne l))
  obtain ⟨s,j,i⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show 0 < δ from ht.trans lt))).and d).exists
  have inside : γ s ∈ interior P := by
    by_contra no
    exact front s j ⟨subset_closure i,no⟩
  have arc := isPreconnected_Ioo.image (s := Ioo 0 δ) γ (circle_continuous ..).continuousOn
  refine arc.subset_of_closure_inter_subset isOpen_interior
    ⟨_,⟨s,j,rfl⟩,inside⟩ ?_ ⟨t,⟨ht,lt⟩,rfl⟩
  rintro z ⟨cl,⟨y,hy,rfl⟩⟩
  by_contra no
  exact front y hy ⟨closure_mono interior_subset cl,no⟩

/-- The corresponding side on the other segment cannot be occupied
by a disjoint set. Only the frontier of the first set is constrained. -/
theorem sector_exit {Q : Set Plane} (d : Disjoint P Q) (pa : p ≠ a) (pb : p ≠ b)
    (meet : ∀ x ∈ edgeSet p a, x ∈ edgeSet p b → x = p)
    (near : ∀ᶠ z in nhds p, z ∈ frontier P → z ∈ edgeSet p a ∨ z ∈ edgeSet p b)
    (start : Bank P p a true) (stop : Bank Q p b false) : False := by
  let u := vector p a
  let v := vector p b
  let δ := turn u v
  have ua : 0 < ‖u‖ := norm_pos_iff.mpr (vector_ne pa)
  have vb : 0 < ‖v‖ := norm_pos_iff.mpr (vector_ne pb)
  obtain ⟨r,⟨inside,leave⟩,⟨hr,x⟩,_,y⟩ := (((sector_germ pa near start).and (stop.sweep pb)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ua)).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT vb)))).exists
  let γ := circlePoint p u r
  have last : γ δ = edgePoint p b (r / ‖v‖) :=
    (radial_finish p u v r).trans (radial_start pb r)
  have pos : 0 < δ := by
    refine (turn_range _ _).1.lt_of_ne fun e => ?_
    have a' : γ 0 ∈ edgeSet p a :=
      ⟨_,⟨(div_pos hr ua).le,((div_lt_one ua).mpr x).le⟩,(radial_start pa r).symm⟩
    have b' : γ δ ∈ edgeSet p b := ⟨_,⟨(div_pos hr vb).le,((div_lt_one vb).mpr y).le⟩,last.symm⟩
    apply (radial_turn p u hr (turn_range u u)).1
    rw [(turn_zero_iff u u).mpr rfl,show circlePoint p u r 0 = p from meet _ a' (e.symm ▸ b')]
    exact sub_self (coord p)
  obtain ⟨s,⟨h,k⟩,q⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT pos)).and leave).exists
  have i := inside (δ + -s) (by linarith) (by change _ < δ;linarith)
  rw [radial_follow] at i
  exact disjoint_left.mp d (interior_subset i) q

theorem Bank.reverse {l : Bool} (h : Bank P a b l) : Bank P b a (!l) := by
  intro z m
  rw [openSegment_symm] at m
  filter_upwards [h z m] with x hx
  intro k
  apply hx
  cases l <;> simpa [flank,signedLine_reverse a b] using k

/-- A chamber cannot change sides at a vertex of valence two.
The corner may point either way, or be flat. -/
theorem Bank.pass {U : Set Plane} {l : Bool} {c : Plane} (ab : a ≠ b) (cb : c ≠ b)
    (meet : ∀ x ∈ edgeSet a b, x ∈ edgeSet b c → x = b)
    {r : ℝ} (pos : 0 < r)
    (local' : Metric.ball b r ∩ frontier U ⊆ edgeSet a b ∪ edgeSet b c)
    (first : Bank U a b l) (second : Bank Uᶜ b c l) : False := by
  have e : edgeSet a b = edgeSet b a := by
    rw [SimplePolygonLocal.edgeSet_eq_segment, SimplePolygonLocal.edgeSet_eq_segment,segment_symm]
  rw [e] at meet local'
  have g : ∀ᶠ x in nhds b, x ∈ frontier U → x ∈ edgeSet b a ∨ x ∈ edgeSet b c :=
    Eventually.mono (Metric.ball_mem_nhds _ pos) fun _ m f => local' ⟨m,f⟩
  cases l
  · exact sector_exit disjoint_compl_right ab.symm cb.symm meet g first.reverse second
  apply sector_exit disjoint_compl_left cb.symm ab.symm (fun _ i j => meet _ j i) _ second first.reverse
  rw [frontier_compl]
  exact g.mono fun _ h f => (h f).symm

variable {c : Plane}

/-- The two edge germs agree. The argument works for flat and reflex corners. -/
theorem agree {P : Set Plane} {s t : Bool}
    (ab : a ≠ b) (cb : c ≠ b)
    (meet : ∀ x ∈ edgeSet a b, x ∈ edgeSet b c → x = b)
    {r : ℝ} (pos : 0 < r)
    (local' : Metric.ball b r ∩ frontier P ⊆ edgeSet a b ∪ edgeSet b c)
    (f : ∀ u, 0 < u → u < 1 → SideAt P a b (edgePoint a b u) s)
    (g : ∀ u, 0 < u → u < 1 → SideAt P b c (edgePoint b c u) t) : s = t := by
  by_contra h
  have first := side_bank s f
  have second := side_bank s g
  rw [if_pos rfl] at first
  rw [if_neg (Ne.symm h)] at second
  exact first.pass ab cb meet pos
    ((inter_subset_inter Subset.rfl frontier_interior_subset).trans local') second

end
end PolygonDissection.Research.RowGraph.Secant
