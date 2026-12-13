import PolygonDissection.Research.RowGraph.CornerShift
import PolygonDissection.LeafAngleSupply

/-! # The inside of a straight boundary chain
The whole open segment inherits the inside at any one sample. The
two applications are a subdivided cell and a maximal true edge. -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOrientation
open CellOwnerWitness DirectedCells CellIncidence CellEdgeGraph LeafRigidCorners
open LeafTrueRunSegments SimplePolygonLocal Set Filter
open scoped Classical Topology

variable {P : Set Plane} {a b c d p q x : Plane} {l : Bool}

theorem on_same_line (i : x ∈ edgeSet a b) (j : p ∈ edgeSet a b) (d : x ≠ p) :
    signedLine x p q = 0 ↔ signedLine a b q = 0 := by
  obtain ⟨t,_,rfl⟩ := i
  obtain ⟨s,_,rfl⟩ := j
  rw [signedLine_subsegment,mul_eq_zero,or_iff_right
    (sub_ne_zero.mpr (fun h => d (congrArg (edgePoint a b) h.symm)))]

theorem straight_line (ab : a ≠ b) (sub : segment ℝ a b ⊆ frontier P)
    (m : x ∈ openSegment ℝ a b) (flat : locallyStraight P x) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r ∩ frontier (interior P), signedLine a b y = 0 := by
  obtain ⟨U,o,h,c,d,_,_,e⟩ := flat
  obtain ⟨r,t,u⟩ := Metric.isOpen_iff.mp o _ h
  have support {y} (hy : y ∈ U) (f : y ∈ frontier P) : y ∈ edgeSet c d :=
    (edgeSet_eq_segment ..).symm ▸ (show y ∈ segment ℝ c d ∩ U from e ▸ ⟨f,hy⟩).1
  have a' := openSegment_subset_segment ℝ a b m
  obtain ⟨z,v,b'⟩ := mem_closure_iff.mp
    (show x ∈ closure (openSegment ℝ x a) by rw [closure_openSegment];exact left_mem_segment ..)
    U o h
  have g := (convex_segment a b : Convex ℝ _).openSegment_subset a' (left_mem_segment ..) b'
  have ne : x ≠ z := by
    rintro rfl
    rw [left_mem_openSegment_iff] at b'
    exact ab (left_mem_openSegment_iff.mp (b' ▸ m))
  refine ⟨r,t,fun y k => ?_⟩
  rw [← on_same_line (edgeSet_eq_segment .. ▸ a') (edgeSet_eq_segment .. ▸ g) ne,
    on_same_line (support h (sub a')) (support v (sub g)) ne]
  exact on_line (support (u k.1) (frontier_interior_subset k.2))

theorem along_segment (ab : a ≠ b) (sub : segment ℝ a b ⊆ frontier P)
    (ends : ∀ x ∈ segment ℝ a b, trueCorner P x → x = a ∨ x = b)
    (m : p ∈ openSegment ℝ a b) (seed : SideAt P a b p l)
    (q) (n : q ∈ openSegment ℝ a b) : SideAt P a b q l := by
  have step (y) (g : y ∈ openSegment ℝ a b) := straight_line ab sub g (P := P)
    (by
      by_contra no
      have y' := openSegment_subset_segment ℝ a b g
      rcases ends y y' ⟨sub y',no⟩ with rfl|rfl
      · exact ab (left_mem_openSegment_iff.mp g)
      exact ab (right_mem_openSegment_iff.mp g))
  obtain ⟨W,o,h,k⟩ := seed
  have first : HalfGerm (interior P) a b l p := Eventually.mono (o.mem_nhds h) (fun x y => (k x y).mpr)
  have second : HalfGerm (interior P)ᶜ a b (!l) p := by
    filter_upwards [o.mem_nhds h] with x y i t
    have z := (k x y).mp t
    cases l <;> simp [flank] at i z <;> exact lt_asymm i z
  have e : p ∈ edgeSet a b := (edgeSet_eq_segment ..).symm ▸ openSegment_subset_segment ℝ a b m
  exact HalfGerm.sideAt
    (((uniform_line isOpen_interior ab step l).resolve_right fun bad =>
      first.disjoint (bad p m) ab e disjoint_compl_right) q n)
    (((uniform_line isOpen_interior ab step (!l)).resolve_left fun bad =>
      second.disjoint (bad p m) ab e disjoint_compl_left) q n) ab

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

include hn hv hb hs hex mem in
theorem cell_left (a : Occurrence n s) (t : ℝ) (m : 0 < t) (u : t < 1) :
    SideAt (Q a.1) (D.start a) (D.finish a) (edgePoint (D.start a) (D.finish a) t) true := by
  refine along_segment (a := D.start a) (b := D.finish a) (D.nondegenerate _ _) ?_ ?_
    (inside_point (1/2) (by norm_num) (by norm_num))
    (D.left_germ a.1 a.2) _ (inside_point _ m u)
  · rw [← edgeSet_eq_segment,← occurrence_support D]
    exact cell_boundary V hb hex a
  rw [← edgeSet_eq_segment]
  exact raw_trueCorner_endpoint D V hn hv hb hs hex mem a

end PolygonDissection.Research.RowGraph.Secant
