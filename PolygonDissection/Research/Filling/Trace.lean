import PolygonDissection.Research.RowGraph.Incidence
import PolygonDissection.InteriorScopeBands
import PolygonDissection.Research.RowGraph.PolygonDomains

/-! # Local traces on a finite straight-line graph

A chamber approaching a straight part of the boundary fills a
half-disc. The same fact rules out terminal vertices and rules
out three complementary domains approaching a point of an edge.
-/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope RowGraph.Secant CellOrientation Filter
open scoped Classical Topology
noncomputable section

variable {U V F S : Set Plane} {a b p x y : Plane}

theorem near_star (D : SegmentGraph S) (p : Plane) :
    ∀ᶠ y in nhds p, y ∈ S → y = p ∨ ∃ a b, D.graph.Adj a b ∧
      p ∈ segment ℝ a.val b.val ∧ y ∈ segment ℝ a.val b.val := by
  have g := RowGraph.Incidence.near
    (locallyFinite_of_finite fun q : D.verts × D.verts => segment ℝ q.1.val q.2.val)
    (fun _ => by rw [← SimplePolygonLocal.edgeSet_eq_segment]
                 exact LocalPolygonGeometry.edgeSet_isClosed ..) p
  have k := RowGraph.Incidence.near (locallyFinite_of_finite fun q : D.verts => {q.val})
    (fun _ => isClosed_singleton) p
  filter_upwards [g,k] with y h z m
  rcases D.support.subset m with v|e
  · exact Or.inl (Eq.symm (z ⟨y,v⟩ rfl))
  obtain ⟨i,e⟩ := mem_iUnion.mp e
  obtain ⟨j,e⟩ := mem_iUnion.mp e
  obtain ⟨ij,e⟩ := mem_iUnion.mp e
  exact Or.inr ⟨i,j,ij,h (i,j) e,e⟩

theorem local_line (D : SegmentGraph S) (m : p ∈ S) (v : p ∉ D.verts) :
    ∃ a b : Plane, a ≠ b ∧ ∀ᶠ y in nhds p, y ∈ S → y ∈ segment ℝ a b := by
  obtain ⟨a,k⟩ := mem_iUnion.mp ((D.support.subset m).resolve_left v)
  obtain ⟨b,k⟩ := mem_iUnion.mp k
  obtain ⟨ab,k⟩ := mem_iUnion.mp k
  refine ⟨a,b,fun e => ab.ne (Subtype.ext e),?_⟩
  filter_upwards [near_star D p] with y h z
  rcases h z with rfl|⟨i,j,f,u,t⟩
  · exact k
  rcases D.embedded ab f p ⟨k,u⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨e,_⟩
  · exact t
  · rwa [segment_symm]
  exact (v (e.elim (fun h => h.symm ▸ a.property) (fun h => h.symm ▸ b.property))).elim

theorem touches (op : IsOpen U) (n : a ≠ b) (m : p ∈ closure U)
    (edge : ∀ᶠ y in nhds p, y ∈ frontier U → y ∈ segment ℝ a b) :
    ∃ l, HalfGerm U a b l p := by
  obtain ⟨r,g,h⟩ := Metric.mem_nhds_iff.mp edge
  apply HalfGerm.either op n m
  apply local_flank op g
  rw [SimplePolygonLocal.edgeSet_eq_segment]
  exact fun _ z => h z.1 z.2

theorem no_endpoint (reg : core F = F) (pF : p ∈ frontier F) (n : p ≠ b)
    (only : ∀ᶠ y in nhds p, y ∈ frontier F → y ∈ segment ℝ p b) : False := by
  have cl : IsClosed F := reg ▸ (show IsClosed (core F) from isClosed_closure)
  have inF := pF.1
  rw [cl.closure_eq,← reg] at inF
  obtain ⟨l,u⟩ := touches isOpen_interior n inF (only.mono fun _ h e =>
    h (frontier_interior_subset e))
  obtain ⟨k,v⟩ := touches cl.isOpen_compl n (frontier_eq_closure_inter_closure.subset pF).2
    (by rwa [frontier_compl])
  have full : ∀ᶠ y in nhds p, signedLine p b y = 0 → y ∈ segment ℝ p b := by
    filter_upwards [only,u.both_ways n,v.both_ways n] with y h s t m
    exact h (frontier_eq_closure_inter_closure.symm.subset
      ⟨closure_mono interior_subset (s m),t m⟩)
  let f := AffineMap.lineMap (k := ℝ) p b
  have c : Continuous f := by
    change Continuous (fun t : ℝ => AffineMap.lineMap p b t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have g : Tendsto f (nhdsWithin (0:ℝ) (Iio 0)) (nhds p) :=
    (show f 0 = p by simp [f]) ▸ c.continuousWithinAt
  obtain ⟨t,h,(lt : t < 0)⟩ := ((g.eventually full).and self_mem_nhdsWithin).exists
  rw [segment_eq_image_lineMap,(AffineMap.lineMap_injective ℝ n).mem_set_image] at h
  exact not_le.mpr lt (h (by
    simp [f,AffineMap.lineMap_apply_module,signedLine,AffineSectorTransport.det]
    ring)).1

theorem other_neighbor (reg : core F = F) (D : SegmentGraph (frontier F)) (p skip : D.verts) :
    ∃ q, D.graph.Adj p q ∧ q ≠ skip := by
  by_contra! no
  obtain ⟨b,n,e⟩ : ∃ b : Plane, p.val ≠ b ∧ ∀ q, D.graph.Adj p q → q.val = b := by
    by_cases t : p = skip
    · obtain ⟨b,h⟩ := exists_ne p.val
      exact ⟨b,h.symm,fun q a => (a.ne (t.trans (no _ a).symm)).elim⟩
    exact ⟨skip,fun h => t (Subtype.ext h),fun _ a => congrArg Subtype.val (no _ a)⟩
  apply no_endpoint reg (D.support.symm.subset (Or.inl p.property)) n
  filter_upwards [near_star D p.val] with y h m
  rcases h m with rfl|⟨i,j,ij,t,w⟩
  · exact left_mem_segment ..
  rcases D.proper ij t with rfl|rfl
  · rwa [← e _ ij]
  rwa [← e _ ij.symm,segment_symm]

/-- A single convex patch of the interior meets *all* the open
subsets approaching a generic point of its boundary. -/
theorem shared_patch (D : SegmentGraph (frontier F)) (cl : IsClosed F)
    (fr : p ∈ frontier F) (v : p ∉ D.verts)
    (up : p ∈ closure (interior F)) :
    ∃ C ⊆ interior F, Convex ℝ C ∧
      ∀ U ⊆ interior F, IsOpen U → p ∈ closure U → (U ∩ C).Nonempty := by
  obtain ⟨a,b,n,t⟩ := local_line D fr v
  have m := mem_of_mem_nhds t fr
  rw [← SimplePolygonLocal.edgeSet_eq_segment] at m
  obtain ⟨i,s⟩ := touches isOpen_interior n up (t.mono fun _ h g => h (frontier_interior_subset g))
  obtain ⟨j,w⟩ := touches cl.isOpen_compl n (frontier_eq_closure_inter_closure.subset fr).2
    (by rwa [frontier_compl])
  have ne : i ≠ j := by
    rintro rfl
    exact s.disjoint w n m (disjoint_compl_right.mono_left interior_subset)
  obtain ⟨r,k,h⟩ := Metric.mem_nhds_iff.mp s
  refine ⟨Metric.ball p r ∩ flank a b i,fun _ z => h z.1 z.2,
    (convex_ball ..).inter (flank_convex ..),?_⟩
  intro U sub o hp
  by_contra no
  have empty (l) : HalfGerm Uᶜ a b l p := by
    by_cases e : l = j
    · exact e.symm ▸ (show HalfGerm Uᶜ a b j p from Eventually.mono w
        fun _ y z g => y z (interior_subset (sub g)))
    rw [show l = i from (Bool.eq_not_of_ne e).trans (Bool.eq_not_of_ne ne).symm]
    filter_upwards [Metric.ball_mem_nhds p k] with y q u g
    exact no ⟨y,g,q,u⟩
  obtain ⟨l,z⟩ := HalfGerm.either o n hp (fun l => .inr (empty l))
  exact z.disjoint (empty l) n m disjoint_compl_right

end
end PolygonDissection.Research.Filling
