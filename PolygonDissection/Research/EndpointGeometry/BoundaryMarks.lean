import PolygonDissection.Research.EndpointGeometry.Germs
import PolygonDissection.Research.EndpointGeometry.Boundary
import PolygonDissection.LeafIncidentRays

/-! # Physical characterization of the fixed flags on a convex polygon -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafCornerOccurrences LeafPairTransport
open CellOwnerWitness DirectedCells CellAngularFiber LeafTrueEdges LeafRawTargetProfile
noncomputable section

private theorem vector_ne {a b : Plane} (h : a ≠ b) : vector a b ≠ 0 := by
  intro z; apply h; apply Prod.ext
  · exact (sub_eq_zero.mp (congrArg Complex.re z : b.1-a.1 = 0)).symm
  · exact (sub_eq_zero.mp (congrArg Complex.im z : b.2-a.2 = 0)).symm

/-- Two nonzero chords starting on the same oriented ray share a point
strictly inside both, irrespective of their lengths. -/
theorem openSegments_meet {a b c : Plane} (hb : a ≠ b) (hc : a ≠ c)
    (ha : (vector a b).arg = (vector a c).arg) :
    (openSegment ℝ a b ∩ openSegment ℝ a c).Nonempty := by
  let k := ‖vector a c‖ / ‖vector a b‖
  have hk : 0 < k := div_pos (norm_pos_iff.mpr (vector_ne hc)) (norm_pos_iff.mpr (vector_ne hb))
  have ratio := (Complex.arg_eq_arg_iff (vector_ne hb) (vector_ne hc)).mp ha
  rw [← Complex.ofReal_div] at ratio
  have R : c-a = k • (b-a) := by
    apply Prod.ext
    · simpa [vector,k] using (congrArg Complex.re ratio).symm
    · simpa [vector,k] using (congrArg Complex.im ratio).symm
  let u := 1/(2*(1+k))
  have hd : 0 < 2*(1+k) := by linarith
  have hu : 0 < u := div_pos one_pos hd
  have hu' : u < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have huk : u*k < 1 := by
    dsimp [u]; rw [div_mul_eq_mul_div,one_mul]; exact (div_lt_iff₀ hd).mpr (by linarith)
  rw [openSegment_eq_image',openSegment_eq_image']
  refine ⟨a + u • (c-a),⟨u*k,⟨mul_pos hu hk,huk⟩,?_⟩,⟨u,⟨hu,hu'⟩,rfl⟩⟩
  dsimp only
  rw [R,mul_smul]

variable {A : Type*} [Fintype A] {X : Set Plane} {P : A → Set Plane}
variable (w : Raw (withExterior X P)) (h : RayUnique w)
local notation "D" => w.data

/-- Oriented from the selected endpoint; the set itself is independent of the bit. -/
def Outer (d : Flag w) := segment ℝ (foot w d) (far w d) ⊆ frontier X

private theorem flag_segment (d : Flag w) :
    segment ℝ (foot w d) (far w d) = segment ℝ (w.edges.p d.1) (w.edges.q d.1) := by
  rcases d with ⟨a,b⟩; cases b
  · rfl
  · exact segment_symm ..

omit [Fintype A] in
private theorem ext_frontier (hx : SimplePolygon X) :
    frontier (withExterior X P none) = frontier X :=
  (exterior_data X hx.1.isClosed (SimplePolygonLocal.simple_polygon_regular_closed X hx)).2.2

theorem outside_outer (hx : SimplePolygon X) (e : Outside w) : Outer w e.val := by
  rw [Outer,flag_segment,← ext_frontier (P := P) hx,← e.property]
  exact (w.edges.edge e.val.1).2.2.2.1

theorem outer_of_same_germ (hx : SimplePolygon X) (conv : Convex ℝ X)
    (closedP : ∀ i, IsClosed (P i)) (cover : (⋃ i, P i) = X)
    (d : Free w) (e : Outside w) (hg : germ w d.val = germ w e.val) : Outer w d.val := by
  have hp := (germ_start w d.val).symm.trans ((congrArg w.data.start hg).trans (germ_start w e.val))
  have ha := (germ_ray w d.val).trans ((congrArg (fun r => (ray D r).arg) hg).trans (germ_ray w e.val).symm)
  have hx' := outside_outer w hx e
  unfold Outer at hx'
  have hn := far_ne w e.val
  rw [← hp] at hx' hn ha
  obtain ⟨z,hz,he⟩ := openSegments_meet (far_ne w d.val) hn ha
  have hF := hx' (openSegment_subset_segment ℝ _ _ he)
  have foot_mem (b : Flag w) (r : ¬Exterior w b) : foot w b ∈ X := by
    rcases b with ⟨x,bit⟩
    obtain ⟨i,hi⟩ : ∃ i, w.edges.owner x = some i := Option.ne_none_iff_exists'.mp r
    have mem : foot w (x,bit) ∈ frontier (withExterior X P (w.edges.owner x)) := by
      cases bit
      · exact (w.edges.edge x).2.1.1
      · exact (w.edges.edge x).2.2.1.1
    rw [hi] at mem
    have sub : P i ⊆ X := cover ▸ subset_iUnion P i
    exact sub ((closedP i).frontier_subset mem)
  have hf : far w d.val ∈ X := by
    obtain ⟨⟨x,bit⟩,prop⟩ := d; cases bit
    · exact foot_mem (x,true) prop.1
    · exact foot_mem (x,false) prop.1
  exact (chord_dichotomy conv (foot_mem _ d.property.1) hf).resolve_right (fun hi => hF.2 (hi hz))

private theorem prev_finish (a : Corner D) :
    w.data.finish (w.data.rho.symm a.val) = w.data.start (w.data.phi.symm a.val) := by
  have eq : w.data.rho.symm a.val = w.data.twin (w.data.phi.symm a.val) := by
    apply w.data.rho.injective
    change w.data.rho (w.data.rho.symm a.val) = w.data.phi (w.data.twin (w.data.twin _))
    rw [Equiv.apply_symm_apply,w.data.twin_involutive,Equiv.apply_symm_apply]
  rw [eq]; exact (w.data.twin_reverse _).2

include h in
/-- A piece chord lying on the host boundary at an exterior true corner
must leave along one of the two raw exterior incidences. -/
theorem outer_has_exterior_germ (hx : SimplePolygon X) {C : Finset Plane} (prof : CornerProfile w C)
    (d : Free w) (hp : foot w d.val ∈ C) (hd : Outer w d.val) :
    ∃ e : Outside w, germ w d.val = germ w e.val := by
  obtain ⟨u,hs,hu⟩ := prof.cover _ hp
  let a : Corner D := ⟨u,(prof.stop u hu).mpr (hs ▸ hp)⟩
  have hseg : LocalPolygonGeometry.edgeSet (w.data.start u) (far w d.val) ⊆
      frontier (withExterior X P u.1) := by
    rw [hs,hu,ext_frontier hx,SimplePolygonLocal.edgeSet_eq_segment]; exact hd
  obtain ⟨c,side,k,hk,h₁,h₂⟩ := LeafIncidentRays.boundary_segment_ray D w.vertices w.exactParams
    w.boundary w.vertex_mem u (far w d.val) (hs ▸ (far_ne w d.val).symm) hseg
  obtain ⟨b,hb⟩ : ∃ b : Bool, w.data.finish (germ w (fromCorner w a b)) = c := by
    rcases side with eq|eq
    · exact ⟨false,by rw [germ_fromCorner]; exact eq.symm⟩
    · exact ⟨true,by rw [germ_fromCorner]; exact (prev_finish w a).trans eq.symm⟩
  let f := fromCorner w a b
  have ha : atCorner w f = (a,b) := (atCorner w).apply_symm_apply _
  have ext : Exterior w f := by rw [Exterior,← corner_owner,ha]; exact hu
  have pt : foot w f = w.data.start u := by rw [← corner_foot,ha]
  have st : w.data.start (germ w f) = w.data.start u := (germ_start w f).trans pt
  change w.data.finish (germ w f) = c at hb
  have ratio : vector (foot w d.val) (far w d.val) = (k : ℂ) * ray D (germ w f) := by
    apply Complex.ext <;> simp [vector,ray,st,hb,← hs] <;> assumption
  refine ⟨⟨f,ext⟩,same_ray w h ((germ_start w d.val).trans (st.trans hs).symm) ?_⟩
  rw [← germ_ray,ratio,Complex.arg_real_mul _ hk]

theorem fixed_iff_corner_outer (hx : SimplePolygon X) (conv : Convex ℝ X)
    (closedP : ∀ i, IsClosed (P i)) (cover : (⋃ i, P i) = X)
    {C : Finset Plane} (prof : CornerProfile w C)
    (sharp : ∀ p ∈ C, AllTrueAt w p) (d : Free w) :
    localJoin w h d = d ↔ foot w d.val ∈ C ∧ Outer w d.val := by
  constructor
  · intro fix
    let a : Leaf (localJoin w h) := ⟨d,fix⟩
    have hp : foot w d.val ∈ C := fixedLabels_point w h prof a ▸ (fixedLabels w h prof a).1.property
    let ext : Outside w := (fixedEquivExterior w h) a
    exact ⟨hp,outer_of_same_germ w hx conv closedP cover d ext (fullJoin_germ w h d.val (sharp _ hp)).symm⟩
  · rintro ⟨hp,hd⟩
    obtain ⟨e,hg⟩ := outer_has_exterior_germ w h hx prof d hp hd
    have ne : d.val ≠ e.val := fun eq => d.property.1 (eq ▸ e.property)
    exact (fixed_iff w h d).mpr (mate_of_germ w h ne (sharp _ hp) hg ▸ e.property)

/-- Host-specific discharge of convexity and the angle hypothesis. -/
theorem triangle_fixed_iff {P : A → Set Plane} (t : Raw (withExterior (triangle unitAreaSide) P))
    (ht : RayUnique t) (pieces : ∀ i, SimplePolygon (P i))
    (cover : (⋃ i, P i) = triangle unitAreaSide)
    (dis : Pairwise (fun i k => Disjoint (interior (P i)) (interior (P k))))
    (d : Free t) : localJoin t ht d = d ↔ foot t d.val ∈ triangleCorners ∧ Outer t d.val := by
  have hx := TargetSimpleTriangle.simple_triangle _ unit_side_pos
  obtain ⟨hc,hr,_,hd⟩ := withExterior_data _ _ hx pieces cover dis
  exact fixed_iff_corner_outer t ht hx (convex_convexHull ℝ _) (fun i => (pieces i).1.isClosed)
    cover (triangle_profile t) (fun p hp => allTrue_of_reflex_exterior t (triangle_profile t)
      hc hr hd hp (fun e he => (triangle_exterior_sector t p e he).2 hp)) d

theorem square_fixed_iff {P : A → Set Plane} (s : Raw (withExterior (square 1) P))
    (hs : RayUnique s) (pieces : ∀ i, SimplePolygon (P i))
    (cover : (⋃ i, P i) = square 1)
    (dis : Pairwise (fun i k => Disjoint (interior (P i)) (interior (P k))))
    (d : Free s) : localJoin s hs d = d ↔ foot s d.val ∈ squareCorners ∧ Outer s d.val := by
  have hx := TargetSimpleSquare.simple_unit_square
  have conv : Convex ℝ (square 1) := by
    rw [TargetSimpleSquare.square_eq_prod]
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  obtain ⟨hc,hr,_,hd⟩ := withExterior_data _ _ hx pieces cover dis
  exact fixed_iff_corner_outer s hs hx conv (fun i => (pieces i).1.isClosed) cover (square_profile s)
    (fun p hp => allTrue_of_reflex_exterior s (square_profile s) hc hr hd hp
      (fun e he => (square_exterior_sector s p e he).2 hp)) d

end
end PolygonDissection.Research.EndpointGeometry
