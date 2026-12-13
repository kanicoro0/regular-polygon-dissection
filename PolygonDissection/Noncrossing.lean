import PolygonDissection.SimplePolygonLocal

open Set
namespace PolygonDissection.Noncrossing
open LocalPolygonGeometry AffineSectorTransport LineBoundaryTransport SimplePolygonLocal
noncomputable section

def upper (r : ℝ) : Set Plane := Ioo (-r) r ×ˢ Ioo 0 r
def lower (r : ℝ) : Set Plane := Ioo (-r) r ×ˢ Ioo (-r) 0

theorem small_segment_point (w : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint 0 w t ∈ LocalSectors.box r := by
  have hc : Continuous (GeometricSubdivision.edgePoint (0 : Plane) w) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have ho : IsOpen ((GeometricSubdivision.edgePoint (0 : Plane) w) ⁻¹' LocalSectors.box r) :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage hc
  have hz : (0 : ℝ) ∈ (GeometricSubdivision.edgePoint (0 : Plane) w) ⁻¹' LocalSectors.box r := by
    constructor <;> constructor <;> dsimp [GeometricSubdivision.edgePoint] <;> linarith
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  let t := min ε 1 / 2
  have ht : 0 < t := half_pos (lt_min hε zero_lt_one)
  have htε : t < ε := by have := min_le_left ε 1; dsimp [t]; linarith [lt_min hε zero_lt_one]
  have ht1 : t ≤ 1 := by have := min_le_right ε 1; dsimp [t]; linarith [lt_min hε zero_lt_one]
  refine ⟨t,ht,ht1,hball ?_⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using htε

/-- If both sides of a locally straight boundary meet Q, regular closedness
forces an intrusion into the interior of P. -/
theorem straight_box_excludes_both_sides (P Q : Set Plane) (hP : IsClosed P)
    (hreg : closure (interior P) = P) (hp : (0 : Plane) ∈ frontier P)
    {r : ℝ} (hr : 0 < r)
    (hchart : LocalSectors.box r ∩ frontier P = LocalSectors.box r ∩ {z : Plane | z.2=0})
    (hdis : Disjoint Q (interior P))
    (hup : (upper r ∩ Q).Nonempty) (hlo : (lower r ∩ Q).Nonempty) : False := by
  have hU : IsOpen (LocalSectors.box r) := isOpen_Ioo.prod isOpen_Ioo
  have h0 : (0 : Plane) ∈ LocalSectors.box r := by constructor <;> constructor <;> dsimp <;> linarith
  have hcl : (0 : Plane) ∈ closure (interior P) := by rw [hreg]; rw [hP.frontier_eq] at hp; exact hp.1
  obtain ⟨x,hxU,hxI⟩ := mem_closure_iff.mp hcl _ hU h0
  have havoid (S : Set Plane) (hS : S ⊆ LocalSectors.box r) (hy : ∀ z ∈ S, z.2 ≠ 0) :
      Disjoint S (frontier P) := by
    apply Set.disjoint_left.mpr
    intro z hz hf
    have hzero := ((Set.ext_iff.mp hchart z).mp ⟨hS hz,hf⟩).2
    exact hy z hz hzero
  have huavoid : Disjoint (upper r) (frontier P) := by
    apply havoid _ (fun z hz => ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩)
    exact fun z hz => ne_of_gt hz.2.1
  have hlavoid : Disjoint (lower r) (frontier P) := by
    apply havoid _ (fun z hz => ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩)
    exact fun z hz => ne_of_lt hz.2.2
  have huout : upper r ⊆ Pᶜ := by
    rcases RegularClosedFromSectors.side_dichotomy P (upper r) hP
      (((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo 0 r)).isPreconnected) huavoid with hi | ho
    · obtain ⟨z,hzS,hzQ⟩ := hup
      exact False.elim (Set.disjoint_left.mp hdis hzQ (hi hzS))
    · exact ho
  have hlout : lower r ⊆ Pᶜ := by
    rcases RegularClosedFromSectors.side_dichotomy P (lower r) hP
      (((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected) hlavoid with hi | ho
    · obtain ⟨z,hzS,hzQ⟩ := hlo
      exact False.elim (Set.disjoint_left.mp hdis hzQ (hi hzS))
    · exact ho
  have hxy : x.2 ≠ 0 := by
    intro hzero
    have hf : x ∈ frontier P := ((Set.ext_iff.mp hchart x).mpr ⟨hxU,hzero⟩).2
    rw [hP.frontier_eq] at hf
    exact hf.2 hxI
  rcases lt_or_gt_of_ne hxy with h | h
  · exact hlout ⟨hxU.1,hxU.2.1,h⟩ (interior_subset hxI)
  · exact huout ⟨hxU.1,h,hxU.2.2⟩ (interior_subset hxI)

/-- A transverse segment through the origin enters both sides of every small
straight-boundary neighborhood, contradicting closed-part/interior exclusion. -/
theorem normalized_transverse_segment (P Q : Set Plane) (hP : IsClosed P)
    (hreg : closure (interior P) = P) (hp : (0 : Plane) ∈ frontier P)
    {r : ℝ} (hr : 0 < r)
    (hchart : LocalSectors.box r ∩ frontier P = LocalSectors.box r ∩ {z : Plane | z.2=0})
    (hdis : Disjoint Q (interior P)) (c d : Plane) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (he : GeometricSubdivision.edgePoint c d s = 0)
    (htrans : c.2 ≠ d.2) (hseg : edgeSet c d ⊆ Q) : False := by
  have hz : (1-s)*c.2+s*d.2 = 0 := by
    have hh := congrArg Prod.snd he
    dsimp [GeometricSubdivision.edgePoint] at hh
    nlinarith
  have hc0 : c.2 ≠ 0 := by
    intro hc
    have hm : s*d.2=0 := by simpa [hc] using hz
    have hd0 := (mul_eq_zero.mp hm).resolve_left (ne_of_gt hs0)
    exact htrans (hc.trans hd0.symm)
  have hsign : (c.2 < 0 ∧ 0 < d.2) ∨ (0 < c.2 ∧ d.2 < 0) := by
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · left
      refine ⟨hc,?_⟩
      by_contra hd
      have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hs1) hc
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos hs0.le (le_of_not_gt hd)
      linarith
    · right
      refine ⟨hc,?_⟩
      by_contra hd
      have hpos := mul_pos (sub_pos.mpr hs1) hc
      have hnonneg := mul_nonneg hs0.le (le_of_not_gt hd)
      linarith
  have hpseg : (0 : Plane) ∈ segment ℝ c d := by
    rw [← edgeSet_eq_segment]
    exact ⟨s,⟨hs0.le,hs1.le⟩,he⟩
  have hsubsetC : edgeSet 0 c ⊆ Q := by
    rw [edgeSet_eq_segment]
    exact ((convex_segment (𝕜 := ℝ) c d).segment_subset hpseg (left_mem_segment ℝ c d)).trans
      (by simpa only [edgeSet_eq_segment] using hseg)
  have hsubsetD : edgeSet 0 d ⊆ Q := by
    rw [edgeSet_eq_segment]
    exact ((convex_segment (𝕜 := ℝ) c d).segment_subset hpseg (right_mem_segment ℝ c d)).trans
      (by simpa only [edgeSet_eq_segment] using hseg)
  obtain ⟨tc,htc,htc1,hcbox⟩ := small_segment_point c hr
  obtain ⟨td,htd,htd1,hdbox⟩ := small_segment_point d hr
  have hcQ := hsubsetC (show GeometricSubdivision.edgePoint 0 c tc ∈ edgeSet 0 c from
    ⟨tc,⟨htc.le,htc1⟩,rfl⟩)
  have hdQ := hsubsetD (show GeometricSubdivision.edgePoint 0 d td ∈ edgeSet 0 d from
    ⟨td,⟨htd.le,htd1⟩,rfl⟩)
  have hcY : (GeometricSubdivision.edgePoint 0 c tc).2 = tc*c.2 := by simp [GeometricSubdivision.edgePoint]
  have hdY : (GeometricSubdivision.edgePoint 0 d td).2 = td*d.2 := by simp [GeometricSubdivision.edgePoint]
  apply straight_box_excludes_both_sides P Q hP hreg hp hr hchart hdis
  · rcases hsign with h | h
    · refine ⟨_,⟨hdbox.1,?_,hdbox.2.2⟩,hdQ⟩
      rw [hdY]; exact mul_pos htd h.2
    · refine ⟨_,⟨hcbox.1,?_,hcbox.2.2⟩,hcQ⟩
      rw [hcY]; exact mul_pos htc h.1
  · rcases hsign with h | h
    · refine ⟨_,⟨hcbox.1,hcbox.2.1,?_⟩,hcQ⟩
      rw [hcY]; exact mul_neg_of_pos_of_neg htc h.1
    · refine ⟨_,⟨hdbox.1,hdbox.2.1,?_⟩,hdQ⟩
      rw [hdY]; exact mul_neg_of_pos_of_neg htd h.2

/-- A transverse crossing of an actual locally straight part boundary and an
interior point of a second part's segment is impossible. -/
theorem no_transverse_crossing (P Q : Set Plane)
    (hP : ProblemStatement.SimplePolygon P) (hdis : Disjoint Q (interior P))
    (a b c d p : Plane) (hab : a ≠ b) (t s : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (heP : GeometricSubdivision.edgePoint a b t = p)
    (heQ : GeometricSubdivision.edgePoint c d s = p)
    (hsegQ : edgeSet c d ⊆ Q)
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N) (hp : p ∈ frontier P)
    (hboundary : N ∩ frontier P = N ∩ edgeSet a b) :
    det (b.1-a.1,b.2-a.2) (d.1-c.1,d.2-c.2) = 0 := by
  by_contra htrans
  let u : Plane := (b.1-a.1,b.2-a.2)
  let Ju : Plane := (-u.2,u.1)
  have hu : u ≠ 0 := by
    intro h
    apply hab
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u] at hx hy <;> linarith
  have hd : det u Ju ≠ 0 := ne_of_gt (perpendicular_det_pos u hu)
  let F := chart p u Ju hd
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hFa : F (-t,0) = a := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju]
    all_goals rw [← heP]; dsimp [GeometricSubdivision.edgePoint]; ring
  have hFb : F (1-t,0) = b := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju]
    all_goals rw [← heP]; dsimp [GeometricSubdivision.edgePoint]; ring
  have hseg : F '' (Icc (-t) (1-t) ×ˢ ({0} : Set ℝ)) = edgeSet a b := by
    rw [← horizontal_segment (-t) (1-t) (by linarith)]
    change affine p u Ju '' edgeSet (-t,0) (1-t,0) = _
    rw [affine_image_edge]
    change edgeSet (F (-t,0)) (F (1-t,0)) = _
    rw [hFa,hFb]
  obtain ⟨ε,hε,hεN⟩ := Metric.isOpen_iff.mp (F.isOpen_preimage.mpr hN)
    (0,0) (by change F (0,0) ∈ N; simpa only [hF0] using hpN)
  let r := min ε (min t (1-t))
  have hr : 0 < r := lt_min hε (lt_min ht0 (sub_pos.mpr ht1))
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε _)).trans hεN
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ {z : Plane | z.2=0} := by
    rw [← interval_in_box (L := -t) (R := 1-t)
      (by simp only [neg_neg]; exact (min_le_right ε _).trans (min_le_left t (1-t)))
      ((min_le_right ε _).trans (min_le_right t (1-t))),← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hn : F z ∈ N := hbox hz
    have hh := Set.ext_iff.mp hboundary (F z)
    rw [← hseg] at hh
    simpa only [mem_inter_iff,hn,true_and,mem_preimage,F.injective.mem_set_image] using hh
  have hclosed : IsClosed (F ⁻¹' P) := hP.1.isClosed.preimage F.continuous
  have hreg : closure (interior (F ⁻¹' P)) = F ⁻¹' P := by
    rw [← F.preimage_interior,← F.preimage_closure,simple_polygon_regular_closed P hP]
  have hfp : (0 : Plane) ∈ frontier (F ⁻¹' P) := by
    rw [← F.preimage_frontier]
    change F (0,0) ∈ frontier P
    rwa [hF0]
  have hdis' : Disjoint (F ⁻¹' Q) (interior (F ⁻¹' P)) := by
    rw [← F.preimage_interior]
    exact Set.disjoint_left.mpr (fun z hzQ hzP => Set.disjoint_left.mp hdis hzQ hzP)
  have he : GeometricSubdivision.edgePoint (F.symm c) (F.symm d) s = 0 := by
    apply F.injective
    change affine p u Ju (GeometricSubdivision.edgePoint (F.symm c) (F.symm d) s) = _
    rw [affine_edgePoint]
    change GeometricSubdivision.edgePoint (F (F.symm c)) (F (F.symm d)) s = F (0,0)
    rw [F.apply_symm_apply,F.apply_symm_apply,heQ,hF0]
  have hym : (F.symm c).2 ≠ (F.symm d).2 := by
    intro hh
    change (u.1*(c.2-p.2)-u.2*(c.1-p.1))/det u Ju =
      (u.1*(d.2-p.2)-u.2*(d.1-p.1))/det u Ju at hh
    have hnum := congrArg (fun z : ℝ => z * det u Ju) hh
    simp only [div_mul_cancel₀ _ hd] at hnum
    apply htrans
    dsimp [det,u] at hnum ⊢
    nlinarith
  have himage : F '' edgeSet (F.symm c) (F.symm d) = edgeSet c d := by
    change affine p u Ju '' edgeSet (F.symm c) (F.symm d) = _
    rw [affine_image_edge]
    change edgeSet (F (F.symm c)) (F (F.symm d)) = _
    rw [F.apply_symm_apply,F.apply_symm_apply]
  apply normalized_transverse_segment (F ⁻¹' P) (F ⁻¹' Q) hclosed hreg hfp hr hnorm hdis'
    (F.symm c) (F.symm d) s hs0 hs1 he hym
  intro z hz
  apply hsegQ
  rw [← himage]
  exact mem_image_of_mem F hz

/-- From the original SimplePolygon definitions, choose a raw boundary list
and prove every crossing away from its vertices is collinear. -/
theorem simple_polygon_boundary_non_crossing (P Q : Set Plane)
    (hP : ProblemStatement.SimplePolygon P) (hQ : ProblemStatement.SimplePolygon Q)
    (hdis : Disjoint (interior P) (interior Q)) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → Plane, Function.Injective v ∧
      frontier P = (⋃ i, ProblemStatement.edge v i) ∧
      ∀ p ∈ frontier P, (∀ i, p ≠ v i) →
        ∀ c d : Plane, ∀ s : ℝ, 0 < s → s < 1 →
          GeometricSubdivision.edgePoint c d s = p → edgeSet c d ⊆ Q →
          ∃ k : Fin n, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
            GeometricSubdivision.edgePoint (v k) (v (ProblemStatement.next k)) t = p ∧
            det ((v (ProblemStatement.next k)).1-(v k).1,
                 (v (ProblemStatement.next k)).2-(v k).2) (d.1-c.1,d.2-c.2) = 0 := by
  classical
  obtain ⟨n,hn,v,hv,hboundary,hsimple⟩ := hP.2.2
  refine ⟨n,hn,v,hv,hboundary,?_⟩
  intro p hp hnov c d s hs0 hs1 heQ hsegQ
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
  obtain ⟨k,r,hr,hloc⟩ := local_boundary_off_vertices v next hrawsimple p
    (by rw [← hraw]; exact hp) hnov
  have hpseg : p ∈ edgeSet (v k) (v (next k)) :=
    (hloc p (Metric.mem_ball_self hr)).mp (by rw [← hraw]; exact hp)
  obtain ⟨t,ht,heP⟩ := hpseg
  have ht0 : 0 < t := by
    by_contra h
    have hz : t=0 := le_antisymm (le_of_not_gt h) ht.1
    apply hnov k
    rw [← heP,hz]
    simp [GeometricSubdivision.edgePoint]
  have ht1 : t < 1 := by
    by_contra h
    have hz : t=1 := le_antisymm ht.2 (le_of_not_gt h)
    apply hnov (next k)
    rw [← heP,hz]
    simp [GeometricSubdivision.edgePoint]
  have hab : v k ≠ v (next k) := by
    intro h
    exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using (hv h).symm)
  have hN : Metric.ball p r ∩ frontier P = Metric.ball p r ∩ edgeSet (v k) (v (next k)) := by
    ext x
    exact and_congr_right (fun hx => by rw [hraw]; exact hloc x hx)
  have hzero := no_transverse_crossing P Q hP
    (simple_polygon_no_intrusion Q P hQ hdis.symm) (v k) (v (next k)) c d p hab t s
    ht0 ht1 hs0 hs1 heP heQ hsegQ (Metric.ball p r) Metric.isOpen_ball
    (Metric.mem_ball_self hr) hp hN
  refine ⟨k,t,ht0,ht1,?_,?_⟩
  · simpa only [next,rotate_eq_next] using heP
  · simpa only [next,rotate_eq_next] using hzero

end
end PolygonDissection.Noncrossing

#print axioms PolygonDissection.Noncrossing.small_segment_point

#print axioms PolygonDissection.Noncrossing.straight_box_excludes_both_sides

#print axioms PolygonDissection.Noncrossing.normalized_transverse_segment

#print axioms PolygonDissection.Noncrossing.no_transverse_crossing

#print axioms PolygonDissection.Noncrossing.simple_polygon_boundary_non_crossing
