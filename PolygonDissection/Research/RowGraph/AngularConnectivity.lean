import PolygonDissection.Research.RowGraph.Banks
import PolygonDissection.Research.RowGraph.FaceSum

/-! # Rotation and connectivity from the order of outgoing rays -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellAngularFiber
open LeafAngleSupply LeafIncidentRays DirectedAngle Aligned
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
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
  (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))

include hn hv hb hs hex mem hd

open Filter Topology Set

omit hn hv hb hs hex mem in
/-- The owner of a repeated angular germ is unique. The angle of
the germ may be the cut angle π or the outgoing argument itself. -/
theorem same_germ {p : Plane} {a b : Fiber D p} {g : ℝ → ℝ → Plane}
    (ha : ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0),
      g r t ∈ interior (Q a.val.1))
    (hb' : ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0),
      g r t ∈ interior (Q b.val.1)) : a = b := by
  obtain ⟨r,f,k⟩ := (ha.and hb').exists
  obtain ⟨ε,l,t⟩ := (f.and k).exists
  apply Subtype.ext
  exact CellKernelCount.same_start_owner D _ _ (a.property.trans b.property.symm)
    (Classical.byContradiction fun h => Set.disjoint_left.mp (hd h) l t)

/-- Test just after each outgoing argument. -/
theorem ray_injective (p : Plane) : Function.Injective (angleKey D p) := by
  intro a b e
  have test (i : Fiber D p) : ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0),
      CellAngularCircle.circlePoint p (ray D i.val) r s ∈ interior (Q i.val.1) := by
    have bank := side_bank true (cell_left D V hn hv hb hs hex mem i.val)
    rw [if_pos rfl] at bank
    have t := bank.sweep (D.nondegenerate i.val.1 i.val.2)
    change ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0),
      CellAngularCircle.circlePoint (D.start i.val) (ray D i.val) r s ∈ interior (Q i.val.1) at t
    rw [i.property] at t
    exact t
  have u := test a
  unfold CellAngularCircle.circlePoint at u
  change (ray D a.val).arg = (ray D b.val).arg at e
  rw [e] at u
  exact same_germ D hd (g := CellAngularCircle.circlePoint p (ray D b.val)) u (test b)

/-- The only nonincreasing step of the local permutation, if
present, belongs to the owner immediately below the negative axis.
No assumption that the closed faces are regular is used. -/
theorem unique_descent (p : Plane) (a b : Fiber D p)
    (ha : angleKey D p (ccw D p a) ≤ angleKey D p a)
    (hb' : angleKey D p (ccw D p b) ≤ angleKey D p b) : a = b := by
  have inj := ray_injective D V hn hv hb hs hex mem hd p
  have g (i : Fiber D p) (h : angleKey D p (ccw D p i) ≤ angleKey D p i) :=
    wrap_germ D V hn hv hb hs hex mem i.val (h.lt_of_ne (inj.ne (ccw_ne D p i)))
  have u := g a ha
  have v := g b hb'
  rw [a.property] at u
  rw [b.property] at v
  exact same_germ D hd (g := below p) u v

/-- One complete turn by telescoping the arguments. -/
theorem angle_sum (p : Plane) [Fintype (Fiber D p)] [Nonempty (Fiber D p)] :
    ∑ d : Fiber D p, sectorAngle D p d = 2 * π := by
  let k := angleKey D p
  let σ := ccw D p
  have inj := ray_injective D V hn hv hb hs hex mem hd p
  obtain ⟨m,_,peak⟩ := Finset.exists_max_image Finset.univ k Finset.univ_nonempty
  have h := peak (σ m) (Finset.mem_univ _)
  have iff (d) : k (σ d) < k d ↔ d = m :=
    ⟨fun a => unique_descent D V hn hv hb hs hex mem hd p d m a.le h,
     fun e => e.symm ▸ h.lt_of_ne (inj.ne (ccw_ne D p m))⟩
  have perm : Function.Bijective σ := Finite.injective_iff_bijective.mp fun i j e =>
    Subtype.ext (D.rho.symm.injective (congrArg Subtype.val e))
  change (∑ d, (k (σ d) - k d + if k (σ d) < k d then 2*π else 0)) = _
  simp only [iff,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [show ∑ d, k (σ d) = ∑ d, k d from Equiv.sum_comp (Equiv.ofBijective σ perm) k,
    sub_self,zero_add]
  rw [Finset.sum_eq_single m,if_pos rfl]
  · intro i _ e
    exact if_neg e
  simp

/-- The same descent forces every invariant of the rotation to be constant. -/
theorem rotation (a b : Occurrence n s) (e : D.start a = D.start b) :
    ∃ m : ℕ, (D.rho : Occurrence n s → Occurrence n s)^[m] a = b := by
  let p := D.start b
  have along := constant_of_one_descent (ccw D p) (angleKey D p)
    (unique_descent D V hn hv hb hs hex mem hd p)
    (fun i => D.rho.SameCycle a i.val) (fun _ => propext Equiv.Perm.sameCycle_inv_apply_right)
    ⟨a,e⟩ ⟨b,rfl⟩
  obtain ⟨m,_,h⟩ := (along.mp (.refl _ _)).exists_pow_eq'
  exact ⟨m,by rwa [Equiv.Perm.coe_pow] at h⟩

/-- Every invariant label class touches a negatively oriented
face. At its lowest, leftmost point take the last ray in argument
order. Its sector wraps through the cut. -/
theorem negative {Y : Type*} (L : Plane → Y)
    (step : ∀ d, L (D.start d) = L (D.finish d)) (d : Occurrence n s) :
    ∃ j, curvatureSum D j = -(2 * π) ∧ ∃ y, L (D.start d) = L (D.start ⟨j,y⟩) := by
  let U := {t // L (D.start d) = L (D.start t)}
  letI : Nonempty U := ⟨⟨d,rfl⟩⟩
  obtain ⟨t,m⟩ := Simple.support (fun t : U => coord (D.start t.val))
  let p := D.start t.val
  have inj := ray_injective D V hn hv hb hs hex mem hd p
  obtain ⟨⟨⟨j,y⟩,hy⟩,_,maximal⟩ := Finset.exists_max_image Finset.univ (angleKey D p)
    ⟨⟨t.val,rfl⟩,Finset.mem_univ _⟩
  let z : Fiber D p := ⟨⟨j,y⟩,hy⟩
  have lt : (ray D (D.twin (D.phi.symm ⟨j,y⟩))).arg < (ray D ⟨j,y⟩).arg :=
    (maximal (ccw D p z) (Finset.mem_univ _)).lt_of_ne (inj.ne (ccw_ne D p z))
  have same : L (D.start d) = L (D.start ⟨j,y⟩) := t.property.trans (congrArg L hy.symm)
  refine ⟨j,?_,y,same⟩
  rw [sign_at D V hn hv hs hex mem j y ?_,if_pos lt]
  intro x
  unfold vertices
  rw [hy]
  exact m ⟨⟨j,x⟩,same.trans (face_vertex_label D L step j y x)⟩

/-- If only one face may be unbounded it must turn clockwise
and the cell graph must be connected. Neither statement requires
a choice of coordinates for the host or a global interior model. -/
theorem outside_connected (i : I) (compact : ∀ j, j ≠ i → IsCompact (Q j)) :
    curvatureSum D i = -(2 * π) ∧
    ∀ a b : Occurrence n s, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q) (D.start a) (D.start b) := by
  have touch (L : Plane → Prop) (step : ∀ d, L (D.start d) = L (D.finish d)) (d) :
      curvatureSum D i = -(2 * π) ∧ ∃ x, L (D.start d) = L (D.start ⟨i,x⟩) := by
    obtain ⟨j,t,h⟩ := negative D V hn hv hb hs hex mem hd L step d
    by_cases e : j = i
    · subst j
      exact ⟨t,h⟩
    rw [bounded D V hn hv hb hs hex mem j (compact j e)] at t
    linarith [Real.pi_pos]
  obtain ⟨y⟩ := face_nonempty D V hn hb hex mem i
  refine ⟨(touch (fun _ => True) (fun _ => rfl) ⟨i,y⟩).1,fun a b => ?_⟩
  let L (x : Plane) := Relation.ReflTransGen
    (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q) (D.start a) x
  have step (d) : L (D.start d) = L (D.finish d) := propext
    ⟨fun h => h.tail ⟨d,rfl,rfl⟩,
     fun h => h.tail ⟨D.twin d,(D.twin_reverse d).1,(D.twin_reverse d).2⟩⟩
  obtain ⟨x,hx⟩ := (touch L step a).2
  obtain ⟨z,hz⟩ := (touch L step b).2
  change L (D.start b)
  rw [hz,← face_vertex_label D L step i x z,← hx]

end
end PolygonDissection.Research.RowGraph.Secant
