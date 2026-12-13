import PolygonDissection.CellFaceOrder

open Set
namespace PolygonDissection.CellOrientation
open AffineSectorTransport LocalPolygonGeometry GeometricSubdivision
open RegularClosedFromSectors
noncomputable section

/-- The actual choice of interior side is forced by regular closedness.
This works for straight rectangles and the two sectors at a corner.
Neither a choice of orientation nor connectedness of the whole interior
is a hypothesis. -/
theorem two_side_choice {X : Type*} [TopologicalSpace X]
    (P U A B : Set X) (p : X) (hc : IsClosed P)
    (hreg : closure (interior P) = P)
    (hU : IsOpen U) (hpU : p ∈ U) (hp : p ∈ frontier P)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hpartition : U \ frontier P = A ∪ B) :
    (A ⊆ interior P ∧ B ⊆ Pᶜ) ∨
      (B ⊆ interior P ∧ A ⊆ Pᶜ) := by
  have ha : A ⊆ U \ frontier P := by rw [hpartition]; exact subset_union_left
  have hb : B ⊆ U \ frontier P := by rw [hpartition]; exact subset_union_right
  have hda : Disjoint A (frontier P) :=
    Set.disjoint_left.mpr (fun x hx hf => (ha hx).2 hf)
  have hdb : Disjoint B (frontier P) :=
    Set.disjoint_left.mpr (fun x hx hf => (hb hx).2 hf)
  have hp' := hp
  rw [hc.frontier_eq] at hp'
  rcases side_dichotomy P A hc hA hda with hiA | hoA <;>
    rcases side_dichotomy P B hc hB hdb with hiB | hoB
  · exfalso
    apply hp'.2
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (hU.mem_nhds hpU)
    intro x hx
    by_cases hxf : x ∈ frontier P
    · rw [hc.frontier_eq] at hxf
      exact hxf.1
    · have hxs : x ∈ A ∪ B := hpartition ▸ (show x ∈ U \ frontier P from ⟨hx,hxf⟩)
      exact hxs.elim (fun h => interior_subset (hiA h)) (fun h => interior_subset (hiB h))
  · exact Or.inl ⟨hiA,hoB⟩
  · exact Or.inr ⟨hiB,hoA⟩
  · exfalso
    have hpcl : p ∈ closure (interior P) := hreg.symm ▸ hp'.1
    obtain ⟨x,hxU,hxI⟩ := mem_closure_iff.mp hpcl U hU hpU
    have hxf : x ∉ frontier P := by
      rw [hc.frontier_eq]
      exact fun h => h.2 hxI
    have hxs : x ∈ A ∪ B := hpartition ▸ (show x ∈ U \ frontier P from ⟨hxU,hxf⟩)
    exact hxs.elim (fun h => hoA h (interior_subset hxI))
      (fun h => hoB h (interior_subset hxI))

/-- In a straight normalized chart the interior is exactly one strict
half of the box. In particular this is stronger than local two-sidedness. -/
theorem straight_interior_choice (P : Set Plane) {r : ℝ} (hr : 0 < r)
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : (0 : Plane) ∈ frontier P)
    (hchart : LocalSectors.box r ∩ frontier P =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0}) :
    (∀ z ∈ LocalSectors.box r, z ∈ interior P ↔ 0 < z.2) ∨
    (∀ z ∈ LocalSectors.box r, z ∈ interior P ↔ z.2 < 0) := by
  let A := Noncrossing.upper r
  let B := Noncrossing.lower r
  have hU : IsOpen (LocalSectors.box r) := isOpen_Ioo.prod isOpen_Ioo
  have h0 : (0 : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hA : IsPreconnected A :=
    ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo 0 r)).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected
  have hpart : LocalSectors.box r \ frontier P = A ∪ B := by
    ext z
    have hh := Set.ext_iff.mp hchart z
    simp only [mem_inter_iff,mem_setOf_eq] at hh
    constructor
    · rintro ⟨hz,hn⟩
      have hne : z.2 ≠ 0 := fun h => hn (hh.mpr ⟨hz,h⟩).2
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hz.1,hz.2.1,h⟩
      · exact Or.inl ⟨hz.1,h,hz.2.2⟩
    · rintro (h | h)
      · have hz : z ∈ LocalSectors.box r :=
          ⟨h.1,by constructor <;> linarith [h.2.1,h.2.2]⟩
        exact ⟨hz,fun hf => (ne_of_gt h.2.1) (hh.mp ⟨hz,hf⟩).2⟩
      · have hz : z ∈ LocalSectors.box r :=
          ⟨h.1,by constructor <;> linarith [h.2.1,h.2.2]⟩
        exact ⟨hz,fun hf => (ne_of_lt h.2.2) (hh.mp ⟨hz,hf⟩).2⟩
  have hin (z : Plane) (hz : z ∈ LocalSectors.box r) (hi : z ∈ interior P) : z.2 ≠ 0 := by
    intro h
    have hf := (Set.ext_iff.mp hchart z).mpr ⟨hz,h⟩
    have hfront := hf.2
    rw [hc.frontier_eq] at hfront
    exact hfront.2 hi
  rcases two_side_choice P (LocalSectors.box r) A B 0 hc hreg hU h0 hp hA hB hpart with h | h
  · left
    intro z hz
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (hin z hz hi) with hn | hy
      · exact False.elim (h.2 (show z ∈ B from ⟨hz.1,hz.2.1,hn⟩) (interior_subset hi))
      · exact hy
    · intro hy
      exact h.1 (show z ∈ A from ⟨hz.1,hy,hz.2.2⟩)
  · right
    intro z hz
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (hin z hz hi) with hy | hn
      · exact hy
      · exact False.elim (h.2 (show z ∈ A from ⟨hz.1,hn,hz.2.2⟩) (interior_subset hi))
    · intro hy
      exact h.1 (show z ∈ B from ⟨hz.1,hz.2.1,hy⟩)

/-- In the independent-ray chart, interior membership is exactly inner
or exactly outer, including the exclusion of the boundary rays. -/
theorem corner_interior_choice (P : Set Plane) {r : ℝ} (hr : 0 < r)
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : (0 : Plane) ∈ frontier P)
    (hchart : LocalSectors.box r ∩ frontier P =
      LocalSectors.box r ∩ LocalSectors.rays) :
    (∀ z ∈ LocalSectors.box r, z ∈ interior P ↔ z ∈ LocalSectors.inner r) ∨
    (∀ z ∈ LocalSectors.box r, z ∈ interior P ↔ z ∈ LocalSectors.outer r) := by
  have h0 : (0 : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hpart : LocalSectors.box r \ frontier P =
      LocalSectors.inner r ∪ LocalSectors.outer r := by
    rw [← LocalSectors.sides_partition]
    ext z
    have hz := Set.ext_iff.mp hchart z
    simp only [mem_diff,mem_inter_iff] at hz ⊢
    tauto
  have hmem (z : Plane) (hz : z ∈ LocalSectors.box r) (hi : z ∈ interior P) :
      z ∈ LocalSectors.inner r ∪ LocalSectors.outer r := by
    rw [← hpart]
    refine ⟨hz,?_⟩
    rw [hc.frontier_eq]
    exact fun h => h.2 hi
  rcases two_side_choice P (LocalSectors.box r) (LocalSectors.inner r)
    (LocalSectors.outer r) 0 hc hreg (isOpen_Ioo.prod isOpen_Ioo) h0 hp
    (LocalSectors.inner_preconnected r) (LocalSectors.outer_preconnected hr) hpart with h | h
  · left
    intro z hz
    exact ⟨fun hi => (hmem z hz hi).resolve_right
      (fun ho => h.2 ho (interior_subset hi)),fun hi => h.1 hi⟩
  · right
    intro z hz
    exact ⟨fun hi => (hmem z hz hi).resolve_left
      (fun ho => h.2 ho (interior_subset hi)),fun hi => h.1 hi⟩

def signedLine (a b z : Plane) : ℝ :=
  det (b.1-a.1,b.2-a.2) (z.1-a.1,z.2-a.2)

/-- A germ of the interior along an oriented straight line. The witness
neighborhood may shrink; no numerical radius is built into the bit. -/
def SideAt (P : Set Plane) (a b p : Plane) (left : Bool) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
    ∀ z ∈ U, z ∈ interior P ↔
      (if left then 0 < signedLine a b z else signedLine a b z < 0)

theorem sideAt_open (P : Set Plane) (a b : Plane) (left : Bool) :
    IsOpen {p : Plane | SideAt P a b p left} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨U,hU,hp,h⟩
  exact Filter.mem_of_superset (hU.mem_nhds hp)
    (fun q hq => ⟨U,hU,hq,h⟩)

/-- Translation along the supporting line leaves its determinant unchanged. -/
theorem signedLine_chart (a b : Plane) (t : ℝ) (z : Plane) :
    signedLine a b (affine (edgePoint a b t) (b.1-a.1,b.2-a.2)
      (-(b.2-a.2),b.1-a.1) z) =
    ((b.1-a.1)^2+(b.2-a.2)^2)*z.2 := by
  dsimp [signedLine,det,affine,edgePoint]
  ring

theorem direction_ne_zero (a b : Plane) (hab : a ≠ b) :
    ((b.1-a.1,b.2-a.2) : Plane) ≠ 0 := by
  intro h
  apply hab
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> dsimp at hx hy <;> linarith

def edgeChart (a b : Plane) (t : ℝ) (hab : a ≠ b) : Plane ≃ₜ Plane :=
  chart (edgePoint a b t) (b.1-a.1,b.2-a.2)
    (-(b.2-a.2),b.1-a.1)
    (ne_of_gt (perpendicular_det_pos _ (direction_ne_zero a b hab)))

theorem edgeChart_zero (a b : Plane) (t : ℝ) (hab : a ≠ b) :
    edgeChart a b t hab 0 = edgePoint a b t := by
  ext <;> simp [edgeChart,chart,affine]

theorem direction_norm_pos (a b : Plane) (hab : a ≠ b) :
    0 < (b.1-a.1)^2+(b.2-a.2)^2 := by
  have h := perpendicular_det_pos _ (direction_ne_zero a b hab)
  dsimp [det] at h
  nlinarith

/-- Pinned Mathlib exposes mul_neg_iff but not its positive-left specialization. -/
theorem mul_neg_iff_pos_left {a b : ℝ} (ha : 0 < a) :
    a*b < 0 ↔ b < 0 := by
  rw [mul_neg_iff]
  simp [ha,not_lt_of_ge ha.le]

/-- A straight chart gives a side germ along the specified raw direction.
The chart here is the same positive-determinant perpendicular chart used
in the verified geometry modules, not an arbitrary affine frame. -/
theorem sideAt_of_straight_chart (P : Set Plane) (a b : Plane) (t : ℝ)
    (hab : a ≠ b)
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : edgePoint a b t ∈ frontier P)
    {r : ℝ} (hr : 0 < r)
    (hchart : LocalSectors.box r ∩ frontier ((edgeChart a b t hab) ⁻¹' P) =
        LocalSectors.box r ∩ {z : Plane | z.2 = 0}) :
    ∃ left : Bool, SideAt P a b (edgePoint a b t) left := by
  let F := edgeChart a b t hab
  have hF0 : F (0,0) = edgePoint a b t := edgeChart_zero a b t hab
  have hc' := hc.preimage F.continuous
  have hr' : closure (interior (F ⁻¹' P)) = F ⁻¹' P := by
    rw [← F.preimage_interior,← F.preimage_closure,hreg]
  have hp' : (0 : Plane) ∈ frontier (F ⁻¹' P) := by
    rw [← F.preimage_frontier]
    change F (0,0) ∈ frontier P
    rw [hF0]
    exact hp
  have hd := direction_norm_pos a b hab
  have hval (z : Plane) : signedLine a b (F z) =
      ((b.1-a.1)^2+(b.2-a.2)^2)*z.2 := signedLine_chart a b t z
  have h0 : (0 : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hU : IsOpen (F '' LocalSectors.box r) :=
    F.isOpen_image.mpr (isOpen_Ioo.prod isOpen_Ioo)
  have hpU : edgePoint a b t ∈ F '' LocalSectors.box r := ⟨0,h0,hF0⟩
  rcases straight_interior_choice (F ⁻¹' P) hr hc' hr' hp' hchart with h | h
  · refine ⟨true,F '' LocalSectors.box r,hU,hpU,?_⟩
    rintro z ⟨w,hw,rfl⟩
    have he := h w hw
    rw [← F.preimage_interior] at he
    change F w ∈ interior P ↔ 0 < signedLine a b (F w)
    rw [hval]
    exact he.trans (mul_pos_iff_of_pos_left hd).symm
  · refine ⟨false,F '' LocalSectors.box r,hU,hpU,?_⟩
    rintro z ⟨w,hw,rfl⟩
    have he := h w hw
    rw [← F.preimage_interior] at he
    change F w ∈ interior P ↔ signedLine a b (F w) < 0
    rw [hval]
    exact he.trans (mul_neg_iff_pos_left hd).symm


/-- Any open neighborhood of a point on the raw line contains a point
strictly to its left. The explicit perpendicular chart is enough. -/
theorem positive_sample (a b : Plane) (t : ℝ) (hab : a ≠ b)
    (U : Set Plane) (hU : IsOpen U) (hp : edgePoint a b t ∈ U) :
    ∃ z ∈ U, 0 < signedLine a b z := by
  let F := edgeChart a b t hab
  have hopen : IsOpen (F ⁻¹' U) := F.isOpen_preimage.mpr hU
  have h0 : (0 : Plane) ∈ F ⁻¹' U := by
    change F 0 ∈ U
    rw [edgeChart_zero]
    exact hp
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hz : ((0,r/2) : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hm : F (0,r/2) ∈ U := hball (by
    rw [← box_eq_ball]
    exact hz)
  refine ⟨F (0,r/2),hm,?_⟩
  change 0 < signedLine a b (affine (edgePoint a b t)
    (b.1-a.1,b.2-a.2) (-(b.2-a.2),b.1-a.1) (0,r/2))
  rw [signedLine_chart]
  exact mul_pos (direction_norm_pos a b hab) (half_pos hr)

theorem sideAt_unique (P : Set Plane) (a b : Plane) (t : ℝ)
    (hab : a ≠ b) (l m : Bool)
    (hl : SideAt P a b (edgePoint a b t) l)
    (hm : SideAt P a b (edgePoint a b t) m) : l = m := by
  obtain ⟨U,hU,hpU,hUside⟩ := hl
  obtain ⟨W,hW,hpW,hWside⟩ := hm
  obtain ⟨z,hz,hpos⟩ := positive_sample a b t hab (U ∩ W)
    (hU.inter hW) ⟨hpU,hpW⟩
  have h := (hUside z hz.1).symm.trans (hWside z hz.2)
  cases l <;> cases m <;> simp_all [not_lt_of_ge hpos.le]

/-- The unique side germ is constant on the whole relative interior.
Open-set separation on Ioo is used instead of choosing a finite
cover of a noncompact open segment. -/
theorem sideAt_constant (P : Set Plane) (a b : Plane) (hab : a ≠ b)
    (hex : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ l : Bool, SideAt P a b (edgePoint a b t) l) :
    ∃ l : Bool, ∀ t : ℝ, 0 < t → t < 1 →
      SideAt P a b (edgePoint a b t) l := by
  let A : Set ℝ := {t | SideAt P a b (edgePoint a b t) true}
  let B : Set ℝ := {t | SideAt P a b (edgePoint a b t) false}
  have hcont : Continuous (edgePoint a b) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hA : IsOpen A := (sideAt_open P a b true).preimage hcont
  have hB : IsOpen B := (sideAt_open P a b false).preimage hcont
  have hdis : Disjoint A B := Set.disjoint_left.mpr (fun t htA htB =>
    Bool.noConfusion (sideAt_unique P a b t hab true false htA htB))
  have hcover : Ioo (0 : ℝ) 1 ⊆ A ∪ B := by
    intro t ht
    obtain ⟨l,hl⟩ := hex t ht.1 ht.2
    cases l
    · exact Or.inr hl
    · exact Or.inl hl
  rcases (isPreconnected_Ioo : IsPreconnected (Ioo (0 : ℝ) 1)).subset_or_subset
    hA hB hdis hcover with h | h
  · exact ⟨true,fun t ht0 ht1 => h ⟨ht0,ht1⟩⟩
  · exact ⟨false,fun t ht0 ht1 => h ⟨ht0,ht1⟩⟩

/-- A specified local raw-edge boundary produces the perpendicular chart
required by the preceding results. Reuse horizontal_neighborhood, rather
than introduce a second straight-boundary transport. -/
theorem sideAt_of_raw_neighborhood (P : Set Plane) (a b : Plane)
    (hab : a ≠ b) (hc : IsClosed P) (hreg : closure (interior P) = P)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hp : edgePoint a b t ∈ frontier P)
    (N : Set Plane) (hN : IsOpen N) (hpN : edgePoint a b t ∈ N)
    (hline : N ∩ frontier P = N ∩ edgeSet a b) :
    ∃ l : Bool, SideAt P a b (edgePoint a b t) l := by
  let F := edgeChart a b t hab
  have hF0 : F 0 = edgePoint a b t := edgeChart_zero a b t hab
  have hFa : F (-t,0) = a := by
    apply Prod.ext <;> dsimp [F,edgeChart,chart,affine,edgePoint] <;> ring
  have hFb : F (1-t,0) = b := by
    apply Prod.ext <;> dsimp [F,edgeChart,chart,affine,edgePoint] <;> ring
  have hseg : F '' (Icc (-t) (1-t) ×ˢ ({0} : Set ℝ)) = edgeSet a b := by
    rw [← LineBoundaryTransport.horizontal_segment (-t) (1-t) (by linarith)]
    change affine _ _ _ '' edgeSet (-t,0) (1-t,0) = _
    rw [affine_image_edge]
    change edgeSet (F (-t,0)) (F (1-t,0)) = _
    rw [hFa,hFb]
  have hopen : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  have hzero : (0 : Plane) ∈ F ⁻¹' N := by
    change F 0 ∈ N
    rwa [hF0]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let r := min ε (min t (1-t))
  have hr : 0 < r := lt_min hε (lt_min ht0 (sub_pos.mpr ht1))
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε _)).trans hball
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0} := by
    have hL : r ≤ -(-t) := by
      rw [neg_neg]
      exact (min_le_right ε _).trans (min_le_left t (1-t))
    have hR : r ≤ 1-t := (min_le_right ε _).trans (min_le_right t (1-t))
    rw [← LineBoundaryTransport.interval_in_box hL hR,← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hn : F z ∈ N := hbox hz
    have he := Set.ext_iff.mp hline (F z)
    rw [← hseg] at he
    simpa only [mem_inter_iff,hn,true_and,mem_preimage,F.injective.mem_set_image] using he
  exact sideAt_of_straight_chart P a b t hab hc hreg hp hr hnorm


theorem signedLine_reverse (a b z : Plane) :
    signedLine b a z = -signedLine a b z := by
  dsimp [signedLine,det]
  ring

theorem signedLine_subsegment (a b z : Plane) (u w : ℝ) :
    signedLine (edgePoint a b u) (edgePoint a b w) z =
      (w-u)*signedLine a b z := by
  dsimp [signedLine,det,edgePoint]
  ring

/-- Restricting an oriented raw edge to a positive-length cell does
not change its local interior bit. -/
theorem sideAt_subsegment (P : Set Plane) (a b p : Plane)
    (u w : ℝ) (huw : u < w) (l : Bool)
    (h : SideAt P a b p l) :
    SideAt P (edgePoint a b u) (edgePoint a b w) p l := by
  obtain ⟨U,hU,hp,hside⟩ := h
  refine ⟨U,hU,hp,?_⟩
  intro z hz
  rw [signedLine_subsegment]
  have hpos : 0 < w-u := sub_pos.mpr huw
  cases l
  · exact (hside z hz).trans (mul_neg_iff_pos_left hpos).symm
  · exact (hside z hz).trans (mul_pos_iff_of_pos_left hpos).symm

theorem sideAt_reverse (P : Set Plane) (a b p : Plane) (l : Bool)
    (h : SideAt P a b p l) :
    SideAt P b a p (!l) := by
  obtain ⟨U,hU,hp,hside⟩ := h
  refine ⟨U,hU,hp,?_⟩
  intro z hz
  cases l
  · change z ∈ interior P ↔ 0 < signedLine b a z
    rw [signedLine_reverse,neg_pos]
    exact hside z hz
  · change z ∈ interior P ↔ signedLine b a z < 0
    rw [signedLine_reverse,neg_lt_zero]
    exact hside z hz

/-- Once two distinct owners have been oriented interior-left, equality
of unordered endpoints forces opposite directions. No second common
affine chart or comparison of raw parameters is needed. -/
theorem left_germs_force_swap (P Q : Set Plane) (a b c d : Plane)
    (hab : a ≠ b) (he : ({a,b} : Set Plane) = {c,d})
    (hdis : Disjoint (interior P) (interior Q))
    (hP : SideAt P a b (edgePoint a b (1/2)) true)
    (hQ : SideAt Q c d (edgePoint c d (1/2)) true) :
    a = d ∧ b = c := by
  rcases CellFaceOrder.endpoints_same_or_swapped a b c d hab he with h | h
  · obtain ⟨hac,hbd⟩ := h
    subst c
    subst d
    obtain ⟨U,hU,hpU,hsU⟩ := hP
    obtain ⟨W,hW,hpW,hsW⟩ := hQ
    obtain ⟨z,hz,hpos⟩ := positive_sample a b (1/2) hab
      (U ∩ W) (hU.inter hW) ⟨hpU,hpW⟩
    have h1 : z ∈ interior P := (hsU z hz.1).mpr hpos
    have h2 : z ∈ interior Q := (hsW z hz.2).mpr hpos
    exact False.elim (Set.disjoint_left.mp hdis h1 h2)
  · exact h


/-- Obtain one orientation bit for each raw edge, using the actual
boundary witness. The bit is not an extra hypothesis about the polygon.
The same proof applies to the auxiliary exterior, which is closed and
regular closed but need not be compact. -/
theorem raw_edge_side (P : Set Plane) {n : ℕ} (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (k : Fin n) :
    ∃ l : Bool, ∀ t : ℝ, 0 < t → t < 1 →
      SideAt P (v k) (v (ProblemStatement.next k))
        (edgePoint (v k) (v (ProblemStatement.next k)) t) l := by
  classical
  let a := v k
  let b := v (ProblemStatement.next k)
  have hab : a ≠ b := by
    intro h
    exact SimplePolygonLocal.next_ne_self hn k ((hv h).symm)
  apply sideAt_constant P a b hab
  intro t ht0 ht1
  let p := edgePoint a b t
  have hp : p ∈ edgeSet a b := ⟨t,⟨ht0.le,ht1.le⟩,rfl⟩
  have hpa : p ≠ a := by
    intro h
    have he : edgePoint a b t = edgePoint a b 0 := by
      change p = _
      rw [h]
      simp [edgePoint]
    exact (ne_of_gt ht0) (CellOwnerWitness.edgePoint_injective a b hab he)
  have hpb : p ≠ b := by
    intro h
    have he : edgePoint a b t = edgePoint a b 1 := by
      change p = _
      rw [h]
      simp [edgePoint]
    exact (ne_of_lt ht1) (CellOwnerWitness.edgePoint_injective a b hab he)
  have hraw : frontier P = ⋃ i, edgeSet (v i) (v (ProblemStatement.next i)) := by
    simpa only [SimplePolygonLocal.edgeSet_eq_segment,ProblemStatement.edge] using hb
  have hpf : p ∈ frontier P := by
    rw [hraw]
    exact mem_iUnion.mpr ⟨k,hp⟩
  obtain ⟨r,hr,hloc⟩ := finite_edges_localization
    (Finset.univ : Finset (Fin n)) v (fun i => v (ProblemStatement.next i)) p
  have hline : Metric.ball p r ∩ frontier P = Metric.ball p r ∩ edgeSet a b := by
    ext x
    apply and_congr_right
    intro hx
    constructor
    · intro hxf
      have hxi : x ∈ ⋃ i ∈ (Finset.univ : Finset (Fin n)),
          edgeSet (v i) (v (ProblemStatement.next i)) := by
        rw [hraw] at hxf
        simpa using hxf
      obtain ⟨i,_,hi,hx'⟩ := (hloc x hx).mp hxi
      have hik : i = k := by
        by_contra hne
        have he := hs k i (Ne.symm hne) p (by
          simpa only [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
            using (show p ∈ edgeSet a b ∩ edgeSet (v i) (v (ProblemStatement.next i)) from ⟨hp,hi⟩))
        exact he.1.elim hpa hpb
      subst i
      exact hx'
    · intro h
      rw [hraw]
      exact mem_iUnion.mpr ⟨k,h⟩
  exact sideAt_of_raw_neighborhood P a b hab hc hreg t ht0 ht1 hpf
    (Metric.ball p r) Metric.isOpen_ball (Metric.mem_ball_self hr) hline

end
end PolygonDissection.CellOrientation
