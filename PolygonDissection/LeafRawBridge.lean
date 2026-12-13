import PolygonDissection.LeafTrueEdges
import PolygonDissection.CellKernelCornerBridge

/-! Direct use of the common boundary witness and the existing interior-left
chart. No new subdivision. The true-corner predicate is intrinsic, and the
raw boundary witness need not be minimal. Pending target build. -/
namespace PolygonDissection.LeafRawBridge
open Set ProblemStatement ProblemNormalization LeafRigidCorners
open GeometricSubdivision LocalPolygonGeometry CellOrientation
noncomputable section

theorem mix_eq_edgePoint (a b : Plane) (t : ℝ) :
    mix a b t = edgePoint a b t := by
  apply Prod.ext <;> dsimp [mix,edgePoint] <;> ring

/-- At a nonvertex of the same simple boundary witness the existing
localization isolates exactly one segment, with strict parameter. -/
theorem straight_off_raw_vertices {n : ℕ} (P : Set Plane) (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ i j, i ≠ j → ∀ x ∈ ProblemStatement.edge v i ∩ ProblemStatement.edge v j,
      (x = v i ∨ x = v (ProblemStatement.next i)) ∧
      (x = v j ∨ x = v (ProblemStatement.next j)))
    (p : Plane) (hp : p ∈ frontier P) (hnot : ∀ i, p ≠ v i) :
    locallyStraight P p := by
  let e := finRotate n
  have hb' : frontier P = ⋃ i, edgeSet (v i) (v (e i)) := by
    simp only [hb,e,ProblemStatement.edge,SimplePolygonLocal.rotate_eq_next,
      SimplePolygonLocal.edgeSet_eq_segment]
  have hs' : ∀ i j, i ≠ j →
      edgeSet (v i) (v (e i)) ∩ edgeSet (v j) (v (e j)) ⊆
        ({v i,v (e i)} : Set Plane) ∩ {v j,v (e j)} := by
    intro i j hij x hx
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,e,
      SimplePolygonLocal.rotate_eq_next] using
      hs i j hij x (by simpa [ProblemStatement.edge,
        e,SimplePolygonLocal.edgeSet_eq_segment,SimplePolygonLocal.rotate_eq_next] using hx)
  obtain ⟨k,r,hr,hloc⟩ := local_boundary_off_vertices v e hs' p
    (hb' ▸ hp) hnot
  have hpk := (hloc p (Metric.mem_ball_self hr)).mp (hb' ▸ hp)
  obtain ⟨t,ht,he⟩ := hpk
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => hnot k (by
    rw [← he, ← h]
    simp [edgePoint]))
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h => hnot (e k) (by
    rw [← he,h]
    apply Prod.ext <;> dsimp [edgePoint] <;> ring))
  refine ⟨Metric.ball p r,Metric.isOpen_ball,Metric.mem_ball_self hr,
    v k,v (e k),?_,⟨t,ht0,ht1,?_⟩,?_⟩
  · intro h
    exact SimplePolygonLocal.next_ne_self hn k (by
      simpa [e,SimplePolygonLocal.rotate_eq_next] using (hv h).symm)
  · rw [mix_eq_edgePoint]
    exact he.symm
  · ext x
    constructor
    · rintro ⟨hx,hxr⟩
      exact ⟨by rw [← SimplePolygonLocal.edgeSet_eq_segment]; exact
        (hloc x hxr).mp (hb' ▸ hx),hxr⟩
    · rintro ⟨hx,hxr⟩
      rw [← SimplePolygonLocal.edgeSet_eq_segment] at hx
      exact ⟨hb'.symm ▸ (hloc x hxr).mpr hx,hxr⟩

theorem trueCorner_is_raw_vertex {n : ℕ} (P : Set Plane) (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ i j, i ≠ j → ∀ x ∈ ProblemStatement.edge v i ∩ ProblemStatement.edge v j,
      (x = v i ∨ x = v (ProblemStatement.next i)) ∧
      (x = v j ∨ x = v (ProblemStatement.next j)))
    (p : Plane) (hp : trueCorner P p) :
    ∃ k, v k = p := by
  classical
  by_contra h
  exact hp.2 (straight_off_raw_vertices P v hn hv hb hs p hp.1
    (fun k he => h ⟨k,he.symm⟩))

/-- Two interior-left occurrences with the same ordered endpoints cannot
have distinct owners in an interior-disjoint placement. -/
theorem same_direction_same_owner {A : Type*} (P : A → Set Plane)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (i j : A) (a b : Plane) (hab : a ≠ b)
    (hi : SideAt (P i) a b (edgePoint a b (1/2)) true)
    (hj : SideAt (P j) a b (edgePoint a b (1/2)) true) : i = j := by
  by_contra hn
  have h := left_germs_force_swap (P i) (P j) a b a b hab rfl
    (hdis hn) hi hj
  exact hab h.1

/-- With actual owner and start point, the existing raw occurrence type
has no duplicate. This is the same start injectivity as DirectedCells. -/
theorem raw_owner_start_injective {I : Type*}
    {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : DirectedCells.Data n v s Q)
    (a b : CellOwnerWitness.Occurrence n s)
    (ho : a.1 = b.1) (hp : D.start a = D.start b) : a = b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i = j at ho
  subst j
  exact congrArg (fun c : CellFaceOrder.FaceCell (s i) =>
    (⟨i,c⟩ : CellOwnerWitness.Occurrence n s))
    (D.start_injective i hp)

end
end PolygonDissection.LeafRawBridge
