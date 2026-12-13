import PolygonDissection.Research.RowGraph.AngularGerm
import PolygonDissection.Research.RowGraph.TangentTurn
import PolygonDissection.Research.RowGraph.Motion
import PolygonDissection.Research.RowGraph.SideTrace

/-! # Signed turning on the actual subdivided face cycles -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellAngularFiber CellAngularCircle
open LeafAngleSupply LeafIncidentRays DirectedAngle Aligned
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  (D : Data n v s Q) (V : Finset Plane)
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)

def vertices (i : I) (x : FaceCell (s i)) := coord (D.start ⟨i,x⟩)

theorem finish (i : I) (x : FaceCell (s i)) :
    vertices D i (D.face i x) = coord (D.finish ⟨i,x⟩) :=
  congrArg coord (D.phi_endpoint ⟨i,x⟩)

theorem vertex_cycle (i) :
    (D.face i).IsCycleOn (↑(Finset.univ : Finset (FaceCell (s i)))) := by
  refine ⟨(D.face i).bijOn (by simp),?_⟩
  intro a _ b _
  obtain ⟨m,h⟩ := D.reaches i a b
  exact ⟨m,by rw [zpow_natCast,Equiv.Perm.coe_pow]; exact h⟩

include hn hv hs hex mem in
theorem cell_simple (i) : Simple (D.face i) (vertices D i) := by
  refine ⟨fun _ _ e => D.start_injective i (coord_injective e),fun j e => ?_,?_⟩
  · exact D.nondegenerate i j ((congrArg (fun t => D.start ⟨i,t⟩) e.symm).trans (D.phi_endpoint ⟨i,j⟩))
  intro j k ne z hj hk
  rw [finish] at hj hk
  let y : Plane := (z.re,z.im)
  have m (a) (h : z ∈ segment ℝ (vertices D i a) (coord (D.finish ⟨i,a⟩))) :
      y ∈ occurrenceSet v s ⟨i,a⟩ := by
    rw [occurrence_support D,SimplePolygonLocal.edgeSet_eq_segment]
    exact pullback h
  have hit : y ∈ V := by
    by_contra no
    exact ne (eq_of_heq (Sigma.mk.inj (same_owner_eq V hn hv hs hex mem ⟨i,j⟩ ⟨i,k⟩ rfl y no
      (m j hj) (m k hk))).2)
  have ends (a) (h : y ∈ occurrenceSet v s ⟨i,a⟩) :
      z = vertices D i a ∨ z = coord (D.finish ⟨i,a⟩) := by
    have b : y ∈ occurrenceSet v s ⟨i,a⟩ ∩ (V : Set Plane) := ⟨h,hit⟩
    rw [cell_endpoints D V hex,Set.mem_insert_iff,Set.mem_singleton_iff] at b
    exact b.imp (congrArg coord) (congrArg coord)
  rw [finish,finish]
  exact ⟨ends _ (m j hj),ends _ (m k hk)⟩

variable [Fintype I]

theorem curvature (i) (j : FaceCell (s i)) :
    π - rawAngle D ⟨i,j⟩ = bend (D.face i) (vertices D i) j := by
  rw [rawAngle_turn,bend,swing,neg_sub,finish]
  rfl

def curvatureSum (i) := ∑ j : FaceCell (s i), (π - rawAngle D ⟨i,j⟩)

include hn hv hb hs hex mem in
theorem total (i) : |curvatureSum D i| = 2 * π := by
  letI := face_nonempty D V hn hb hex mem i
  unfold curvatureSum
  simp_rw [curvature]
  exact (cell_simple D V hn hv hs hex mem i).total_turn (vertex_cycle D i)

/-- In a compact planar region a lower bound on the height
of the frontier is a lower bound on the whole region. -/
theorem floor_of_frontier {H : Set Plane} (c : IsCompact H) {y : ℝ}
    (bound : ∀ p ∈ frontier H, y ≤ p.2) (x : Plane) (m : x ∈ H) : y ≤ x.2 := by
  obtain ⟨p,h,l⟩ := c.exists_isMinOn (Set.nonempty_of_mem m) continuous_snd.continuousOn
  refine (bound p ?_).trans (l m)
  rw [c.isClosed.frontier_eq]
  refine ⟨h,fun a => ?_⟩
  obtain ⟨r,t,H⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp a)
  have z : (p.1,p.2-r/2) ∈ Metric.ball p r := by
    rwa [Metric.mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,sub_right_comm,sub_self,zero_sub,
      abs_neg,abs_of_pos (by positivity),max_lt_iff,and_iff_right t,half_lt_self_iff]
  exact not_le.mpr (sub_lt_self _ (half_pos t)) (l (H z))

omit [Fintype I] in
include hb hex mem in
theorem min_at_start (i) (c : IsCompact (Q i)) (x : FaceCell (s i))
    (low : ∀ j, 0 ≤ (vertices D i j - vertices D i x).arg) :
    ∀ z ∈ Q i, (D.start ⟨i,x⟩).2 ≤ z.2 := by
  apply floor_of_frontier c
  have h (j) : (D.start ⟨i,x⟩).2 ≤ (v i j).2 := by
    have front : v i j ∈ frontier (Q i) := by
      rw [hb]
      exact Set.mem_iUnion.mpr ⟨j,left_mem_segment ..⟩
    obtain ⟨⟨l,d⟩,rfl,f⟩ := incident_owner D V hb hex mem i _ (mem i j) front
    have e := Complex.arg_nonneg_iff.mp (low d)
    rw [Complex.sub_im] at e
    rw [← f]
    exact sub_nonneg.mp e
  intro z hz
  rw [hb] at hz
  obtain ⟨j,a,b,ha,hb,e,rfl⟩ := Set.mem_iUnion.mp hz
  change _ ≤ a*(v i j).2 + b*(v i _).2
  have r := add_le_add (mul_le_mul_of_nonneg_left (h j) ha)
    (mul_le_mul_of_nonneg_left (h (ProblemStatement.next j)) hb)
  rwa [← add_mul,e,one_mul] at r

theorem prev_ray (d : Occurrence n s) :
    ray D (D.twin (D.phi.symm d)) =
      coord (D.start (D.phi.symm d)) - coord (D.start d) := by
  have a : D.start (D.twin (D.phi.symm d)) = D.finish (D.phi.symm d) := (D.twin_reverse _).1
  have b : D.finish (D.twin (D.phi.symm d)) = D.start (D.phi.symm d) := (D.twin_reverse _).2
  rw [ray,a,b,prev_finish]
  rfl

open Filter Topology Set

/-- A downward jump in the principal argument means exactly that
the positive sector contains the small rays just past π. One common
test direction suffices for all sectors at the vertex. -/
def below (p : Plane) (r ε : ℝ) : Plane :=
  (p.1 + r * Real.cos (π+ε),p.2 + r * Real.sin (π+ε))

include hn hv hb hs hex mem in
theorem wrap_germ (d : Occurrence n s)
    (bad : (ray D (D.twin (D.phi.symm d))).arg < (ray D d).arg) :
    ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ ε in nhdsWithin (0:ℝ) (Ioi 0), below (D.start d) r ε ∈ interior (Q d.1) := by
  let y := D.twin (D.phi.symm d)
  have e : D.start (D.twin (D.phi.symm d)) = D.start d :=
    ((D.twin_reverse _).1).trans (prev_finish D d)
  have corner : ∀ᶠ z in nhds (D.start d), z ∈ frontier (Q d.1) →
      z ∈ edgeSet (D.start d) (D.finish d) ∨ z ∈ edgeSet (D.start d) (D.finish y) := by
    obtain ⟨U,o,m,k⟩ := incident_neighborhood D V hex hb mem d
    filter_upwards [o.mem_nhds m] with z i f
    have t := k z i f
    rw [← D.twin_cell (D.phi.symm d),occurrence_support D,occurrence_support D,
      e] at t
    exact t
  have v : EndpointGeometry.vector (D.start d) (D.finish y) = ray D y := by
    unfold y
    rw [ray,e];rfl
  have left := side_bank true (cell_left D V hn hv hb hs hex mem d)
  rw [if_pos rfl] at left
  have g := sector_germ (show D.start d ≠ D.finish d from D.nondegenerate d.1 d.2)
    corner (left.mono interior_subset)
  rw [v] at g
  filter_upwards [g] with r inside
  let δ := turn (ray D d) (ray D y)
  have room : π - (ray D d).arg < δ := by
    unfold δ turn
    rw [if_pos bad]
    linarith [(Complex.arg_mem_Ioc (ray D y)).1]
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr room)] with ε ⟨e,h⟩
  have u : circlePoint (D.start d) (ray D d) r (π+ε-(ray D d).arg) ∈ interior (Q d.1) :=
    inside _ (by linarith [Complex.arg_le_pi (ray D d)]) (by change _ < δ;linarith)
  simpa only [circlePoint,add_sub_cancel,below] using u

include hn hv hb hs hex mem in
theorem low_order (d : Occurrence n s) (low : ∀ z ∈ Q d.1, (D.start d).2 ≤ z.2) :
    (ray D d).arg ≤ (ray D (D.twin (D.phi.symm d))).arg := by
  apply le_of_not_gt
  intro bad
  obtain ⟨r,pos,g⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (wrap_germ D V hn hv hb hs hex mem d bad)).exists
  obtain ⟨ε,⟨h,k⟩,m⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT Real.pi_pos)).and g).exists
  have e := low _ (interior_subset m)
  have a := mul_pos pos (Real.sin_pos_of_pos_of_lt_pi h k)
  simp only [below,add_comm π ε,Real.sin_add_pi,mul_neg] at e
  linarith

include hn hv hs hex mem in
theorem sign_at (i) (x : FaceCell (s i))
    (top : ∀ j, 0 ≤ (vertices D i j - vertices D i x).arg ∧
      (vertices D i j - vertices D i x).arg < π) :
    curvatureSum D i = if (ray D (D.twin (D.phi.symm ⟨i,x⟩))).arg < (ray D ⟨i,x⟩).arg
      then -(2 * π) else 2 * π := by
  have h := cell_simple D V hn hv hs hex mem i
  have a : ray D (D.twin (D.phi.symm ⟨i,x⟩)) =
      vertices D i ((D.face i).symm x) - vertices D i x := prev_ray D _
  have b : ray D ⟨i,x⟩ = vertices D i (D.face i x) - vertices D i x := by
    rw [finish]
    rfl
  unfold curvatureSum
  simp_rw [curvature]
  rw [h.fan (vertex_cycle D i) x,h.fan_value top,bend,swing,neg_sub,turn,a,b]
  split <;> ring

include hn hv hb hs hex mem in
theorem bounded (i) (c : IsCompact (Q i)) : curvatureSum D i = 2 * π := by
  letI := face_nonempty D V hn hb hex mem i
  obtain ⟨x,t⟩ := Simple.support (vertices D i)
  have a := low_order D V hn hv hb hs hex mem ⟨i,x⟩
    (min_at_start D V hb hex mem i c x fun j => (t j).1)
  rw [sign_at D V hn hv hs hex mem i x t,if_neg (not_lt.mpr a)]

end
end PolygonDissection.Research.RowGraph.Secant
