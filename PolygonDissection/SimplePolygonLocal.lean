import PolygonDissection.TwoSegmentLocalSides
import PolygonDissection.PolygonBoundaryConnected
import PolygonDissection.ProblemStatement
import Mathlib.Logic.Equiv.Fin.Rotate

open Set
namespace PolygonDissection.SimplePolygonLocal
open LocalPolygonGeometry AffineSectorTransport LineBoundaryTransport TwoSegmentLocalSides
noncomputable section

theorem edgeSet_eq_segment (a b : Plane) : edgeSet a b = segment ℝ a b := by
  rw [segment_eq_image]
  unfold edgeSet
  apply congrArg (fun f : ℝ → Plane => f '' Icc 0 1)
  funext t
  apply Prod.ext <;> dsimp [GeometricSubdivision.edgePoint] <;> ring

theorem rotate_eq_next {n : ℕ} (i : Fin n) : finRotate n i = ProblemStatement.next i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply Fin.ext
    rw [coe_finRotate]
    change (if i = Fin.last n then 0 else i.val+1) = (i.val+1)%(n+1)
    split_ifs with h
    · subst i
      simp
    · rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last h))]

theorem next_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : ProblemStatement.next i ≠ i := by
  intro he
  have hval := congrArg Fin.val he
  dsimp [ProblemStatement.next] at hval
  by_cases hi : i.val+1 < n
  · rw [Nat.mod_eq_of_lt hi] at hval
    omega
  · have ht : i.val+1 = n := by omega
    rw [ht,Nat.mod_self] at hval
    omega

theorem next_next_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ProblemStatement.next (ProblemStatement.next i) ≠ i := by
  intro he
  have hval := congrArg Fin.val he
  dsimp [ProblemStatement.next] at hval
  by_cases h1 : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2 : i.val+2 < n
    · have heq : i.val+1+1 = i.val+2 := by omega
      rw [heq,Nat.mod_eq_of_lt h2] at hval
      omega
    · have heq : i.val+1+1 = n := by omega
      rw [heq,Nat.mod_self] at hval
      omega
  · have heq : i.val+1 = n := by omega
    rw [heq,Nat.mod_self] at hval
    simp only [zero_add,Nat.mod_eq_of_lt (show 1 < n by omega)] at hval
    omega

theorem simple_boundary_preconnected (P : Set Plane) (hP : ProblemStatement.SimpleBoundary P) :
    IsPreconnected (frontier P) := by
  obtain ⟨n,hn,v,hv,hboundary,hsimple⟩ := hP
  have hn0 : 0 < n := by omega
  let w : ℕ → Plane := fun k => v ⟨k%n,Nat.mod_lt k hn0⟩
  apply PolygonBoundaryConnected.boundary_preconnected P w n
  rw [hboundary]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply mem_iUnion₂.mpr
    refine ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩
    rw [edgeSet_eq_segment]
    simpa [w,ProblemStatement.edge,ProblemStatement.next,Nat.mod_eq_of_lt i.isLt] using hi
  · intro hu
    obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hu
    have hkn : k < n := Finset.mem_range.mp hk
    refine mem_iUnion.mpr ⟨⟨k,hkn⟩,?_⟩
    rw [edgeSet_eq_segment] at hx
    simpa [w,ProblemStatement.edge,ProblemStatement.next,Nat.mod_eq_of_lt hkn] using hx


/-- Every boundary point of the original simple-boundary definition has local
sides. This derives the interface rather than adding it to SimplePolygon. -/
theorem simple_boundary_local_sides (P : Set Plane)
    (hP : ProblemStatement.SimpleBoundary P) :
    ∀ p ∈ frontier P, ∃ U A B : Set Plane,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  classical
  obtain ⟨n,hn,v,hv,hboundary,hsimple⟩ := hP
  let next := finRotate n
  have hraw : frontier P = ⋃ i, edgeSet (v i) (v (next i)) := by
    simpa only [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hboundary
  have hrawsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i,v (next i)} : Set Plane) ∩ {v j,v (next j)} := by
    intro i j hij x hx
    have hh := hsimple i j hij x (by simpa only
      [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hx)
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,next,rotate_eq_next] using hh
  intro p hp
  by_cases hvp : ∃ k, p = v k
  · obtain ⟨k,rfl⟩ := hvp
    obtain ⟨r,hr,hloc⟩ := local_boundary_at_vertex v hv next hrawsimple k
    have hbk : v (next k) ≠ v k := by
      intro h
      exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using hv h)
    have hak : v (next.symm k) ≠ v k := by
      intro h
      have he := congrArg next (hv h)
      have heq : next k = k := (by simpa using he.symm)
      exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using heq)
    have hab : v (next.symm k) ≠ v (next k) := by
      intro h
      have he := congrArg next (hv h)
      have heq : next (next k) = k := by simpa using he.symm
      exact next_next_ne_self hn k (by simpa only [next,rotate_eq_next] using heq)
    have hkj : k ≠ next.symm k := by
      intro h
      exact hak (congrArg v h.symm)
    have hinter : edgeSet (v k) (v (next.symm k)) ∩ edgeSet (v k) (v (next k)) ⊆ {v k} := by
      intro x hx
      have hleft : x ∈ edgeSet (v (next.symm k)) (v k) := by
        rw [edge_symmetric]
        exact hx.1
      have hh := hrawsimple k (next.symm k) hkj ⟨hx.2,by simpa using hleft⟩
      simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,next.apply_symm_apply] at hh
      rcases hh.1 with he | he
      · exact he
      rcases hh.2 with ha | ha
      · exact False.elim (hab (ha.symm.trans he))
      · exact ha
    apply two_segments_local_sides P (v k) (v (next.symm k)) (v (next k)) hak hbk hinter
      (Metric.ball (v k) r) Metric.isOpen_ball (Metric.mem_ball_self hr)
    ext x
    constructor
    · rintro ⟨hx,hxf⟩
      have he := (hloc x hx).mp (by rw [← hraw]; exact hxf)
      refine ⟨hx,?_⟩
      simpa only [edge_symmetric (v (next.symm k)) (v k),union_comm] using he
    · rintro ⟨hx,he⟩
      refine ⟨hx,?_⟩
      rw [hraw]
      apply (hloc x hx).mpr
      simpa only [edge_symmetric (v (next.symm k)) (v k),union_comm] using he
  · have hnov : ∀ i, p ≠ v i := fun i hi => hvp ⟨i,hi⟩
    obtain ⟨k,r,hr,hloc⟩ := local_boundary_off_vertices v next hrawsimple p
      (by rw [← hraw]; exact hp) hnov
    have hpk : p ∈ edgeSet (v k) (v (next k)) :=
      (hloc p (Metric.mem_ball_self hr)).mp (by rw [← hraw]; exact hp)
    have hab : v k ≠ v (next k) := by
      intro he
      exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using (hv he).symm)
    apply interior_edge_local_sides P (v k) (v (next k)) p hab hpk (hnov k) (hnov (next k))
      (Metric.ball p r) Metric.isOpen_ball (Metric.mem_ball_self hr)
    ext x
    exact and_congr_right (fun hx => by rw [hraw]; exact hloc x hx)

/-- Regular closedness follows solely from the original SimplePolygon fields. -/
theorem simple_polygon_regular_closed (P : Set Plane)
    (hP : ProblemStatement.SimplePolygon P) : closure (interior P) = P := by
  obtain ⟨hcompact,hinterior,hboundary⟩ := hP
  exact RegularClosedFromSectors.regular_closed_of_local_sides P hcompact.isClosed
    hinterior (PolygonBoundaryConnected.compact_interior_ne_univ P hcompact)
    (simple_boundary_preconnected P hboundary) (simple_boundary_local_sides P hboundary)

/-- For an original simple polygon, interior-disjointness implies exclusion of
its entire closed set from the other part's interior. -/
theorem simple_polygon_no_intrusion (P Q : Set Plane)
    (hP : ProblemStatement.SimplePolygon P)
    (hdis : Disjoint (interior P) (interior Q)) : Disjoint P (interior Q) := by
  rw [← simple_polygon_regular_closed P hP]
  exact hdis.closure_left isOpen_interior

/-- Intersections of interior-disjoint original simple polygons lie on both
boundaries. The shared-boundary property is a conclusion. -/
theorem simple_polygon_intersection_boundary (P Q : Set Plane)
    (hP : ProblemStatement.SimplePolygon P) (hQ : ProblemStatement.SimplePolygon Q)
    (hdis : Disjoint (interior P) (interior Q)) :
    P ∩ Q ⊆ frontier P ∩ frontier Q := by
  have hPQ := simple_polygon_no_intrusion P Q hP hdis
  have hQP := simple_polygon_no_intrusion Q P hQ hdis.symm
  intro x hx
  rw [hP.1.isClosed.frontier_eq,hQ.1.isClosed.frontier_eq]
  exact ⟨⟨hx.1,fun hi => Set.disjoint_left.mp hQP hx.2 hi⟩,
    ⟨hx.2,fun hi => Set.disjoint_left.mp hPQ hx.1 hi⟩⟩

/-- For a family of original simple polygons, the closed-part/interior
exclusion follows from the original pairwise interior-disjointness. -/
theorem family_no_intrusion {I : Type*} (P : I → Set Plane)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    Pairwise (fun i j => Disjoint (P i) (interior (P j))) := by
  intro i j hij
  exact simple_polygon_no_intrusion (P i) (P j) (hP i) (hdis hij)

end
end PolygonDissection.SimplePolygonLocal

#print axioms PolygonDissection.SimplePolygonLocal.edgeSet_eq_segment

#print axioms PolygonDissection.SimplePolygonLocal.rotate_eq_next

#print axioms PolygonDissection.SimplePolygonLocal.next_ne_self

#print axioms PolygonDissection.SimplePolygonLocal.next_next_ne_self

#print axioms PolygonDissection.SimplePolygonLocal.simple_boundary_preconnected

#print axioms PolygonDissection.SimplePolygonLocal.simple_boundary_local_sides

#print axioms PolygonDissection.SimplePolygonLocal.simple_polygon_regular_closed

#print axioms PolygonDissection.SimplePolygonLocal.simple_polygon_no_intrusion

#print axioms PolygonDissection.SimplePolygonLocal.simple_polygon_intersection_boundary
#print axioms PolygonDissection.SimplePolygonLocal.family_no_intrusion
