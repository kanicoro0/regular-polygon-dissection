import PolygonDissection.CellOrientation

open Set
namespace PolygonDissection.CornerOrientation
open AffineSectorTransport LocalPolygonGeometry GeometricSubdivision CellOrientation
open LineBoundaryTransport

noncomputable section

/-- Pure Boolean part of the corner comparison. Keep the decision
procedure separate from the geometric hypotheses. -/
theorem same_bit_of_sign (l m c q : Bool)
    (hl : (if l then c = true else ¬ (c = true)) ↔ q = true)
    (hm : (if m then c = true else ¬ (c = true)) ↔ q = true) :
    l = m := by
  cases l <;> cases m <;> cases c <;> cases q <;> simp_all

/-- Compare the two raw edge bits against one and the same side of a
local corner chart. A closure witness supplies a point in each germ
neighborhood; no uniform germ radius or angular coordinate is needed. -/
theorem bits_agree_of_probe (P : Set Plane) (F : Plane ≃ₜ Plane)
    (A : Set Plane) (a p b x y : Plane) (l m : Bool) (q : Bool)
    (hxy : x ∈ closure A ∧ y ∈ closure A)
    (hP : ∀ z ∈ A, F z ∈ interior P ↔ q = true)
    (hL : ∀ z ∈ A,
      0 < signedLine a p (F z) ↔ 0 < signedLine p b (F z))
    (hpos : ∀ z ∈ A, signedLine a p (F z) ≠ 0 ∧ signedLine p b (F z) ≠ 0)
    (hconst : ∃ c : Bool, ∀ z ∈ A, 0 < signedLine a p (F z) ↔ c = true)
    (hl : SideAt P a p (F x) l) (hm : SideAt P p b (F y) m) : l = m := by
  obtain ⟨c,hc⟩ := hconst
  obtain ⟨U,hU,hx,hUside⟩ := hl
  obtain ⟨W,hW,hy,hWside⟩ := hm
  obtain ⟨z,hzU,hzA⟩ := mem_closure_iff.mp hxy.1 (F ⁻¹' U)
    (F.isOpen_preimage.mpr hU) hx
  obtain ⟨w,hwW,hwA⟩ := mem_closure_iff.mp hxy.2 (F ⁻¹' W)
    (F.isOpen_preimage.mpr hW) hy
  have hz := (hUside (F z) hzU).symm.trans (hP z hzA)
  have hw := (hWside (F w) hwW).symm.trans (hP w hwA)
  have hpz := hc z hzA
  have hpw := (hL w hwA).symm.trans (hc w hwA)
  have hnz := (hpos z hzA).1
  have hnw := (hpos w hwA).2
  have hnz' : signedLine a p (F z) < 0 ↔ ¬ (0 < signedLine a p (F z)) :=
    ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (le_of_not_gt h) hnz⟩
  have hnw' : signedLine p b (F w) < 0 ↔ ¬ (0 < signedLine p b (F w)) :=
    ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (le_of_not_gt h) hnw⟩
  have hleft : (if l then c = true else ¬ (c = true)) ↔ q = true := by
    cases l
    · exact ((not_congr hpz).symm.trans hnz'.symm).trans hz
    · exact hpz.symm.trans hz
  have hright : (if m then c = true else ¬ (c = true)) ↔ q = true := by
    cases m
    · exact ((not_congr hpw).symm.trans hnw'.symm).trans hw
    · exact hpw.symm.trans hw
  exact same_bit_of_sign l m c q hleft hright

/-- A normalized independent corner has one common probe quadrant. -/
theorem independent_corner_bits (P : Set Plane) (a p b : Plane)
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : p ∈ frontier P)
    (hd : det (b.1-p.1,b.2-p.2) (a.1-p.1,a.2-p.2) ≠ 0)
    (l m : Bool)
    (hl : ∀ t : ℝ, 0 < t → t < 1 → SideAt P a p (edgePoint a p t) l)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → SideAt P p b (edgePoint p b t) m)
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩ (edgeSet p a ∪ edgeSet p b)) :
    l = m := by
  let u : Plane := (b.1-p.1,b.2-p.2)
  let v : Plane := (a.1-p.1,a.2-p.2)
  let F := chart p u v hd
  have hF0 : F 0 = p := by ext <;> simp [F,chart,affine]
  have hF1 : F (1,0) = b := by ext <;> simp [F,chart,affine,u]
  have hF2 : F (0,1) = a := by ext <;> simp [F,chart,affine,v]
  have hopen : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  have hzero : (0 : Plane) ∈ F ⁻¹' N := by
    change F 0 ∈ N
    rwa [hF0]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε 1)).trans hball
  have himage : F '' (edgeSet (0,0) (1,0) ∪ edgeSet (0,0) (0,1)) =
      edgeSet p a ∪ edgeSet p b := by
    rw [image_union]
    change affine p u v '' edgeSet (0,0) (1,0) ∪
      affine p u v '' edgeSet (0,0) (0,1) = _
    rw [affine_image_edge,affine_image_edge]
    change edgeSet (F (0,0)) (F (1,0)) ∪ edgeSet (F (0,0)) (F (0,1)) = _
    rw [show F (0,0) = p from hF0,hF1,hF2,union_comm]
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ LocalSectors.rays := by
    rw [← standard_segments_in_box hr hr1,← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hzN : F z ∈ N := hbox hz
    have he := Set.ext_iff.mp hboundary (F z)
    rw [← himage] at he
    simpa only [mem_inter_iff,hzN,true_and,mem_preimage,F.injective.mem_set_image] using he
  have hreg' : closure (interior (F ⁻¹' P)) = F ⁻¹' P := by
    rw [← F.preimage_interior,← F.preimage_closure,hreg]
  have hp' : (0 : Plane) ∈ frontier (F ⁻¹' P) := by
    rw [← F.preimage_frontier]
    change F 0 ∈ frontier P
    rwa [hF0]
  let A := LocalSectors.inner r
  obtain ⟨q,hq⟩ : ∃ q : Bool, ∀ z ∈ A, F z ∈ interior P ↔ q = true := by
    rcases corner_interior_choice (F ⁻¹' P) hr (hc.preimage F.continuous) hreg' hp' hnorm with h | h
    · refine ⟨true,?_⟩
      intro z hz
      have hsub : z ∈ LocalSectors.box r :=
        ⟨⟨by linarith [hz.1.1],hz.1.2⟩,⟨by linarith [hz.2.1],hz.2.2⟩⟩
      have he := h z hsub
      rw [← F.preimage_interior] at he
      exact (show F z ∈ interior P ↔ z ∈ A from he).trans (by simp [hz])
    · refine ⟨false,?_⟩
      intro z hz
      have hsub : z ∈ LocalSectors.box r :=
        ⟨⟨by linarith [hz.1.1],hz.1.2⟩,⟨by linarith [hz.2.1],hz.2.2⟩⟩
      have he := h z hsub
      rw [← F.preimage_interior] at he
      have hn : z ∉ LocalSectors.outer r := fun ho =>
        Set.disjoint_left.mp (LocalSectors.sides_disjoint r) hz ho
      exact (show F z ∈ interior P ↔ z ∈ LocalSectors.outer r from he).trans (by simp [hn])
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := lt_of_lt_of_le hδr hr1
  have hx : ((0,δ) : Plane) ∈ closure A := by
    apply LocalSectors.rays_in_inner_closure hr
    refine ⟨?_,Or.inl ⟨rfl,hδ.le⟩⟩
    constructor <;> constructor <;> dsimp <;> linarith
  have hy : ((δ,0) : Plane) ∈ closure A := by
    apply LocalSectors.rays_in_inner_closure hr
    refine ⟨?_,Or.inr ⟨rfl,hδ.le⟩⟩
    constructor <;> constructor <;> dsimp <;> linarith
  have hFx : F (0,δ) = edgePoint a p (1-δ) := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,v,edgePoint] <;> ring
  have hFy : F (δ,0) = edgePoint p b δ := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,v,edgePoint] <;> ring
  have hL (z : Plane) : signedLine a p (F z) = det u v * z.1 := by
    dsimp [F,chart,affine,signedLine,det,u,v]
    ring
  have hM (z : Plane) : signedLine p b (F z) = det u v * z.2 := by
    dsimp [F,chart,affine,signedLine,det,u,v]
    ring
  apply bits_agree_of_probe P F A a p b (0,δ) (δ,0) l m q ⟨hx,hy⟩ hq
  · intro z hz
    rw [hL,hM,mul_pos_iff_of_pos_right hz.1.1,mul_pos_iff_of_pos_right hz.2.1]
  · intro z hz
    rw [hL,hM]
    exact ⟨mul_ne_zero hd (ne_of_gt hz.1.1),mul_ne_zero hd (ne_of_gt hz.2.1)⟩
  · by_cases h : 0 < det u v
    · exact ⟨true,fun z hz => by rw [hL,mul_pos_iff_of_pos_right hz.1.1]; simp [h]⟩
    · exact ⟨false,fun z hz => by rw [hL,mul_pos_iff_of_pos_right hz.1.1]; simp [h]⟩
  · rw [hFx]
    exact hl (1-δ) (sub_pos.mpr hδ1) (by linarith)
  · rw [hFy]
    exact hm δ hδ hδ1


/-- The flat case uses the same upper rectangle to test the two rays.
The opposite-ray condition follows from their nonintersection, not
from an assumption excluding flat vertices. -/
theorem flat_corner_bits (P : Set Plane) (a p b : Plane)
    (hpa : a ≠ p) (hpb : b ≠ p)
    (hinter : edgeSet p a ∩ edgeSet p b ⊆ {p})
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : p ∈ frontier P)
    (hd0 : det (b.1-p.1,b.2-p.2) (a.1-p.1,a.2-p.2) = 0)
    (l m : Bool)
    (hl : ∀ t : ℝ, 0 < t → t < 1 → SideAt P a p (edgePoint a p t) l)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → SideAt P p b (edgePoint p b t) m)
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩ (edgeSet p a ∪ edgeSet p b)) :
    l = m := by
  let u : Plane := (b.1-p.1,b.2-p.2)
  let v : Plane := (a.1-p.1,a.2-p.2)
  let Ju : Plane := (-u.2,u.1)
  have hu : u ≠ 0 := by
    intro h
    apply hpb
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u] at hx hy <;> linarith
  let F := chart p u Ju (ne_of_gt (perpendicular_det_pos u hu))
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hF1 : F (1,0) = b := by ext <;> simp [F,chart,affine,u]
  have hay : (F.symm a).2 = 0 := by
    change det u v / det u Ju = 0
    rw [hd0,zero_div]
  let s := (F.symm a).1
  have hFa : F (s,0) = a := by
    have he : (s,0) = F.symm a := Prod.ext rfl hay.symm
    rw [he,F.apply_symm_apply]
  have hs0 : s ≠ 0 := by
    intro hs
    apply hpa
    rw [← hFa,hs,hF0]
  have himage (c d : Plane) : F '' edgeSet c d = edgeSet (F c) (F d) :=
    affine_image_edge p u Ju c d
  have hs : s < 0 := by
    by_contra hn
    have hsp : 0 < s := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hs0)
    let t := min s 1 / 2
    have ht0 : 0 < t := by dsimp [t]; exact half_pos (lt_min hsp zero_lt_one)
    have hts : t < s := by
      have := min_le_left s 1
      dsimp [t]; linarith [lt_min hsp zero_lt_one]
    have ht1 : t < 1 := by
      have := min_le_right s 1
      dsimp [t]; linarith [lt_min hsp zero_lt_one]
    have hA : F (t,0) ∈ edgeSet p a := by
      rw [← hF0,← hFa,← himage]
      apply mem_image_of_mem
      rw [horizontal_segment 0 s hsp]
      exact ⟨⟨ht0.le,hts.le⟩,rfl⟩
    have hB : F (t,0) ∈ edgeSet p b := by
      rw [← hF0,← hF1,← himage]
      apply mem_image_of_mem
      rw [horizontal_segment 0 1 zero_lt_one]
      exact ⟨⟨ht0.le,ht1.le⟩,rfl⟩
    have he : F (t,0) = p := hinter ⟨hA,hB⟩
    have he0 : ((t,0) : Plane) = (0,0) := F.injective (he.trans hF0.symm)
    exact (ne_of_gt ht0) (congrArg Prod.fst he0)
  have hseg : F '' (Icc s 1 ×ˢ ({0} : Set ℝ)) = edgeSet p a ∪ edgeSet p b := by
    rw [← horizontal_split hs zero_lt_one,image_union,himage,himage,hFa,hF0,hF1]
    rw [edge_symmetric a p]
  have hopen : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  have hzero : (0 : Plane) ∈ F ⁻¹' N := by
    change F (0,0) ∈ N
    rwa [hF0]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let r := min ε (min (-s) 1)
  have hr : 0 < r := lt_min hε (lt_min (neg_pos.mpr hs) zero_lt_one)
  have hrs : r ≤ -s := (min_le_right ε _).trans (min_le_left (-s) 1)
  have hr1 : r ≤ 1 := (min_le_right ε _).trans (min_le_right (-s) 1)
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε _)).trans hball
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0} := by
    rw [← interval_in_box hrs hr1,← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hn : F z ∈ N := hbox hz
    have he := Set.ext_iff.mp hboundary (F z)
    rw [← hseg] at he
    simpa only [mem_inter_iff,hn,true_and,mem_preimage,F.injective.mem_set_image] using he
  have hreg' : closure (interior (F ⁻¹' P)) = F ⁻¹' P := by
    rw [← F.preimage_interior,← F.preimage_closure,hreg]
  have hp' : (0 : Plane) ∈ frontier (F ⁻¹' P) := by
    rw [← F.preimage_frontier]
    change F (0,0) ∈ frontier P
    rwa [hF0]
  let A := Noncrossing.upper r
  obtain ⟨q,hq⟩ : ∃ q : Bool, ∀ z ∈ A, F z ∈ interior P ↔ q = true := by
    rcases straight_interior_choice (F ⁻¹' P) hr (hc.preimage F.continuous) hreg' hp' hnorm with h | h
    · refine ⟨true,?_⟩
      intro z hz
      have hsub : z ∈ LocalSectors.box r :=
        ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      have he := h z hsub
      rw [← F.preimage_interior] at he
      exact (show F z ∈ interior P ↔ 0 < z.2 from he).trans (by simp [hz.2.1])
    · refine ⟨false,?_⟩
      intro z hz
      have hsub : z ∈ LocalSectors.box r :=
        ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      have he := h z hsub
      rw [← F.preimage_interior] at he
      exact (show F z ∈ interior P ↔ z.2 < 0 from he).trans
        (by simp [not_lt_of_ge hz.2.1.le])
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := lt_of_lt_of_le hδr hr1
  have hδs : δ < -s := lt_of_lt_of_le hδr hrs
  have hcl : closure A = Icc (-r) r ×ˢ Icc 0 r := by
    change closure (Ioo (-r) r ×ˢ Ioo 0 r) = _
    rw [closure_prod_eq,closure_Ioo (show -r ≠ r by linarith),closure_Ioo (ne_of_lt hr)]
  have hx : ((-δ,0) : Plane) ∈ closure A := by
    rw [hcl]
    constructor <;> constructor <;> dsimp <;> linarith
  have hy : ((δ,0) : Plane) ∈ closure A := by
    rw [hcl]
    constructor <;> constructor <;> dsimp <;> linarith
  let t := 1 - δ/(-s)
  have ht0 : 0 < t := by
    dsimp [t]
    linarith [(div_lt_one (neg_pos.mpr hs)).mpr hδs]
  have ht1 : t < 1 := by
    dsimp [t]
    linarith [div_pos hδ (neg_pos.mpr hs)]
  have hFx : F (-δ,0) = edgePoint a p t := by
    rw [← hFa]
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju,edgePoint,t] <;>
      field_simp [ne_of_lt hs] <;> ring
  have hFy : F (δ,0) = edgePoint p b δ := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju,edgePoint] <;> ring
  have hD : 0 < det u Ju := perpendicular_det_pos u hu
  have hL (z : Plane) : signedLine a p (F z) = (-s)*det u Ju*z.2 := by
    rw [← hFa]
    dsimp [F,chart,affine,signedLine,det,u,Ju]
    ring
  have hM (z : Plane) : signedLine p b (F z) = det u Ju*z.2 := by
    dsimp [F,chart,affine,signedLine,det,u,Ju]
    ring
  have hsign (z : Plane) (hz : z ∈ A) :
      0 < signedLine a p (F z) ∧ 0 < signedLine p b (F z) := by
    rw [hL,hM]
    exact ⟨mul_pos (mul_pos (neg_pos.mpr hs) hD) hz.2.1,mul_pos hD hz.2.1⟩
  apply bits_agree_of_probe P F A a p b (-δ,0) (δ,0) l m q ⟨hx,hy⟩ hq
  · intro z hz
    exact iff_of_true (hsign z hz).1 (hsign z hz).2
  · intro z hz
    exact ⟨ne_of_gt (hsign z hz).1,ne_of_gt (hsign z hz).2⟩
  · exact ⟨true,fun z hz => iff_of_true (hsign z hz).1 rfl⟩
  · rw [hFx]
    exact hl t ht0 ht1
  · rw [hFy]
    exact hm δ hδ hδ1


/-- One side bit for the entire raw boundary, on the very same raw
witness used to define the finite cells. Includes the exterior. -/
theorem raw_face_side (P : Set Plane) {n : ℕ} (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (hc : IsClosed P) (hreg : closure (interior P) = P) :
    ∃ l : Bool, ∀ k t, 0 < t → t < 1 →
      SideAt P (v k) (v (ProblemStatement.next k))
        (edgePoint (v k) (v (ProblemStatement.next k)) t) l := by
  classical
  let next := finRotate n
  have hraw : frontier P = ⋃ i, edgeSet (v i) (v (next i)) := by
    simpa only [next,SimplePolygonLocal.edgeSet_eq_segment,
      SimplePolygonLocal.rotate_eq_next,ProblemStatement.edge] using hb
  have hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i,v (next i)} : Set Plane) ∩ {v j,v (next j)} := by
    intro i j hij x hx
    have hh := hs i j hij x (by simpa only
      [next,SimplePolygonLocal.edgeSet_eq_segment,
       SimplePolygonLocal.rotate_eq_next,ProblemStatement.edge] using hx)
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,
      next,SimplePolygonLocal.rotate_eq_next] using hh
  have hex := raw_edge_side P v hn hv hb hs hc hreg
  choose bit hbit using hex
  have hb' (i : Fin n) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      SideAt P (v i) (v (next i)) (edgePoint (v i) (v (next i)) t) (bit i) := by
    simpa only [next,SimplePolygonLocal.rotate_eq_next] using hbit i t ht0 ht1
  have hprev (k : Fin n) : bit (next.symm k) = bit k := by
    obtain ⟨r,hr,hloc⟩ := local_boundary_at_vertex v hv next hsimple k
    have hbk : v (next k) ≠ v k := by
      intro h
      exact SimplePolygonLocal.next_ne_self hn k (by
        simpa only [next,SimplePolygonLocal.rotate_eq_next] using hv h)
    have hak : v (next.symm k) ≠ v k := by
      intro h
      have he := congrArg next (hv h)
      have heq : next k = k := by simpa using he.symm
      exact SimplePolygonLocal.next_ne_self hn k (by
        simpa only [next,SimplePolygonLocal.rotate_eq_next] using heq)
    have hab : v (next.symm k) ≠ v (next k) := by
      intro h
      have he := congrArg next (hv h)
      have heq : next (next k) = k := by simpa using he.symm
      exact SimplePolygonLocal.next_next_ne_self hn k (by
        simpa only [next,SimplePolygonLocal.rotate_eq_next] using heq)
    have hkj : k ≠ next.symm k := fun h => hak (congrArg v h.symm)
    have hinter : edgeSet (v k) (v (next.symm k)) ∩
        edgeSet (v k) (v (next k)) ⊆ {v k} := by
      intro x hx
      have hleft : x ∈ edgeSet (v (next.symm k)) (v k) := by
        rw [edge_symmetric]
        exact hx.1
      have hh := hsimple k (next.symm k) hkj ⟨hx.2,by simpa using hleft⟩
      simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,next.apply_symm_apply] at hh
      rcases hh.1 with he | he
      · exact he
      rcases hh.2 with ha | ha
      · exact False.elim (hab (ha.symm.trans he))
      · exact ha
    let N := Metric.ball (v k) r
    have hpN : v k ∈ N := Metric.mem_ball_self hr
    have hN : IsOpen N := Metric.isOpen_ball
    have hp : v k ∈ frontier P := by
      rw [hraw]
      exact mem_iUnion.mpr ⟨k,0,⟨le_refl 0,zero_le_one⟩,by simp [edgePoint]⟩
    have hline : N ∩ frontier P =
        N ∩ (edgeSet (v k) (v (next.symm k)) ∪ edgeSet (v k) (v (next k))) := by
      ext x
      apply and_congr_right
      intro hx
      rw [hraw,hloc x hx,edge_symmetric (v (next.symm k)) (v k),union_comm]
    have hleft (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
        SideAt P (v (next.symm k)) (v k)
          (edgePoint (v (next.symm k)) (v k) t) (bit (next.symm k)) := by
      simpa only [next.apply_symm_apply] using hb' (next.symm k) t ht0 ht1
    by_cases hd : det ((v (next k)).1-(v k).1,(v (next k)).2-(v k).2)
        ((v (next.symm k)).1-(v k).1,(v (next.symm k)).2-(v k).2) = 0
    · exact flat_corner_bits P _ _ _ hak hbk hinter hc hreg hp hd _ _
        hleft (hb' k) N hN hpN hline
    · exact independent_corner_bits P _ _ _ hc hreg hp hd _ _
        hleft (hb' k) N hN hpN hline
  have hstep (k : Fin n) : bit k = bit (ProblemStatement.next k) := by
    have he := hprev (next k)
    rw [next.symm_apply_apply] at he
    simpa only [next,SimplePolygonLocal.rotate_eq_next] using he
  have h0n : 0 < n := by omega
  let seed : Fin n := ⟨0,h0n⟩
  have hall := CellFaceOrder.raw_closed_all (fun k => bit k = bit seed)
    seed rfl (fun k hk => (hstep k).symm.trans hk)
  refine ⟨bit seed,?_⟩
  intro k t ht0 ht1
  rw [← hall k]
  exact hbit k t ht0 ht1

end
end PolygonDissection.CornerOrientation
