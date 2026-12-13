import PolygonDissection.CommonEdgeOwners

open Set
namespace PolygonDissection.CommonStraightChart
open LocalPolygonGeometry AffineSectorTransport LineBoundaryTransport SimplePolygonLocal Noncrossing
noncomputable section

/-- A specified original boundary list yields a straight neighborhood at every
point away from its vertices. Endpoints and the interior parameter are retained. -/
theorem raw_straight_at_point (P : Set Plane) {n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → Plane) (hv : Function.Injective v)
    (hb : frontier P = ⋃ i, ProblemStatement.edge v i)
    (hs : ∀ i j, i ≠ j → ∀ x ∈ ProblemStatement.edge v i ∩ ProblemStatement.edge v j,
      (x=v i ∨ x=v (ProblemStatement.next i)) ∧ (x=v j ∨ x=v (ProblemStatement.next j)))
    (p : Plane) (hp : p ∈ frontier P) (hnov : ∀ i, p ≠ v i) :
    ∃ a b : Plane, a ≠ b ∧ edgeSet a b ⊆ frontier P ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ GeometricSubdivision.edgePoint a b t = p ∧
      ∃ N : Set Plane, IsOpen N ∧ p ∈ N ∧ N ∩ frontier P = N ∩ edgeSet a b := by
  classical
  let next := finRotate n
  have hraw : frontier P = ⋃ i, edgeSet (v i) (v (next i)) := by
    simpa only [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hb
  have hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i,v (next i)} : Set Plane) ∩ {v j,v (next j)} := by
    intro i j hij x hx
    have he := hs i j hij x (by simpa only
      [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hx)
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,next,rotate_eq_next] using he
  obtain ⟨k,r,hr,hloc⟩ := local_boundary_off_vertices v next hsimple p
    (by rw [← hraw]; exact hp) hnov
  obtain ⟨t,ht,he⟩ := (hloc p (Metric.mem_ball_self hr)).mp (by rw [← hraw]; exact hp)
  have ht0 : 0 < t := by
    by_contra h
    have hz : t=0 := le_antisymm (le_of_not_gt h) ht.1
    apply hnov k
    rw [← he,hz]; simp [GeometricSubdivision.edgePoint]
  have ht1 : t < 1 := by
    by_contra h
    have hz : t=1 := le_antisymm ht.2 (le_of_not_gt h)
    apply hnov (next k)
    rw [← he,hz]; simp [GeometricSubdivision.edgePoint]
  refine ⟨v k,v (next k),?_,?_,t,ht0,ht1,he,Metric.ball p r,
    Metric.isOpen_ball,Metric.mem_ball_self hr,?_⟩
  · intro heq
    exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using (hv heq).symm)
  · rw [hraw]
    exact subset_iUnion (fun i => edgeSet (v i) (v (next i))) k
  · ext x
    exact and_congr_right (fun hx => by rw [hraw]; exact hloc x hx)

/-- Pointwise straight neighborhoods and closedness supply a uniform chart
for a finite family, including the neighborhoods excluding absent regions. -/
theorem uniform_straight_chart {I : Type*} [Fintype I]
    (P : I → Set Plane) (hc : ∀ i, IsClosed (P i))
    (hloc : ∀ i, (0 : Plane) ∈ P i → ∃ N : Set Plane,
      IsOpen N ∧ (0 : Plane) ∈ N ∧ N ∩ frontier (P i) = N ∩ {z : Plane | z.2=0}) :
    ∃ r : ℝ, 0 < r ∧
      (∀ i, (0 : Plane) ∈ P i → LocalSectors.box r ∩ frontier (P i) =
        LocalSectors.box r ∩ {z : Plane | z.2=0}) ∧
      (∀ i, (0 : Plane) ∉ P i → Disjoint (LocalSectors.box r) (P i)) := by
  classical
  have hex : ∀ i, ∃ N : Set Plane, IsOpen N ∧ (0 : Plane) ∈ N ∧
      ((0 : Plane) ∈ P i → N ∩ frontier (P i) = N ∩ {z : Plane | z.2=0}) ∧
      ((0 : Plane) ∉ P i → Disjoint N (P i)) := by
    intro i
    by_cases hi : (0 : Plane) ∈ P i
    · obtain ⟨N,hN,h0,he⟩ := hloc i hi
      exact ⟨N,hN,h0,fun _ => he,fun h => False.elim (h hi)⟩
    · refine ⟨(P i)ᶜ,(hc i).isOpen_compl,hi,fun h => False.elim (hi h),?_⟩
      exact fun _ => disjoint_compl_left
  choose N hN h0 hline habsent using hex
  have hopen : IsOpen (⋂ i, N i) := isOpen_iInter_of_finite hN
  have hz : (0 : Plane) ∈ ⋂ i, N i := mem_iInter.mpr h0
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen 0 hz
  have hsub (i : I) : LocalSectors.box r ⊆ N i := by
    rw [box_eq_ball]
    exact hball.trans (iInter_subset N i)
  refine ⟨r,hr,?_,?_⟩
  · intro i hi
    ext z
    apply and_congr_right
    intro hz
    have he := Set.ext_iff.mp (hline i hi) z
    simpa only [mem_inter_iff,hsub i hz,true_and] using he
  · intro i hi
    exact (habsent i hi).mono_left (hsub i)

theorem scalar_endpoints_straddle (c d t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (he : (1-t)*c+t*d=0) (hne : c ≠ d) : min c d < 0 ∧ 0 < max c d := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le,max_eq_right h.le]
    constructor
    · nlinarith [mul_pos ht0 (sub_pos.mpr h)]
    · nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr h)]
  · rw [min_eq_right h.le,max_eq_left h.le]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr h)]
    · nlinarith [mul_pos ht0 (sub_pos.mpr h)]

/-- A horizontal segment through the origin supplies a straight neighborhood
without choosing new local coordinates. -/
theorem horizontal_neighborhood (P : Set Plane) (c d : Plane) (hcd : c ≠ d)
    (hc : c.2=0) (hd : d.2=0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (he : GeometricSubdivision.edgePoint c d t = 0)
    (N : Set Plane) (hN : IsOpen N) (h0N : (0 : Plane) ∈ N)
    (hboundary : N ∩ frontier P = N ∩ edgeSet c d) :
    ∃ U : Set Plane, IsOpen U ∧ (0 : Plane) ∈ U ∧
      U ∩ frontier P = U ∩ {z : Plane | z.2=0} := by
  have hcx : c.1 ≠ d.1 := fun h => hcd (Prod.ext h (hc.trans hd.symm))
  have hx0 : (1-t)*c.1+t*d.1=0 := by
    have hx := congrArg Prod.fst he
    dsimp [GeometricSubdivision.edgePoint] at hx
    nlinarith
  have hs := scalar_endpoints_straddle c.1 d.1 t ht0 ht1 hx0 hcx
  let L := min c.1 d.1
  let R := max c.1 d.1
  have hseg : edgeSet c d = Icc L R ×ˢ ({0} : Set ℝ) := by
    have ec : c=(c.1,0) := Prod.ext rfl hc
    have ed : d=(d.1,0) := Prod.ext rfl hd
    rw [ec,ed]
    rcases lt_or_gt_of_ne hcx with h | h
    · simpa [L,R,min_eq_left h.le,max_eq_right h.le] using horizontal_segment c.1 d.1 h
    · rw [edge_symmetric]
      simpa [L,R,min_eq_right h.le,max_eq_left h.le] using horizontal_segment d.1 c.1 h
  let r := min (-L) R
  have hr : 0 < r := lt_min (neg_pos.mpr hs.1) hs.2
  refine ⟨N ∩ LocalSectors.box r,hN.inter (isOpen_Ioo.prod isOpen_Ioo),?_,?_⟩
  · refine ⟨h0N,?_⟩
    constructor <;> constructor <;> dsimp <;> linarith
  · have hbox := interval_in_box (L := L) (R := R) (r := r)
      (min_le_left (-L) R) (min_le_right (-L) R)
    rw [hseg] at hboundary
    ext z
    apply and_congr_right
    intro hz
    have he1 := Set.ext_iff.mp hboundary z
    have he2 := Set.ext_iff.mp hbox z
    simp only [mem_inter_iff,hz.1,hz.2,true_and] at he1 he2
    exact he1.trans he2

/-- One affine chart works simultaneously for all raw boundaries at a point
away from all their vertices. Its existence is derived using noncrossing. -/
theorem raw_boundaries_common_chart {I : Type*} [Fintype I]
    (P : I → Set Plane) (hc : ∀ i, IsClosed (P i))
    (hreg : ∀ i, closure (interior (P i)) = P i)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (n : I → ℕ) (hn : ∀ i, 3 ≤ n i) (v : ∀ i, Fin (n i) → Plane)
    (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (P i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i, ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧ (x=v i l ∨ x=v i (ProblemStatement.next l)))
    (p : Plane) (hnov : ∀ i k, p ≠ v i k)
    (anchor : I) (hanchor : ProblemStatement.SimplePolygon (P anchor))
    (hpanchor : p ∈ frontier (P anchor)) :
    ∃ F : Plane ≃ₜ Plane, F (0,0)=p ∧ ∃ r : ℝ, 0 < r ∧
      (∀ i, p ∈ P i → LocalSectors.box r ∩ frontier (F ⁻¹' P i) =
        LocalSectors.box r ∩ {z : Plane | z.2=0}) ∧
      (∀ i, p ∉ P i → Disjoint (LocalSectors.box r) (F ⁻¹' P i)) := by
  classical
  obtain ⟨a,b,hab,_,t,ht0,ht1,heP,N,hN,hpN,hNline⟩ :=
    raw_straight_at_point (P anchor) (hn anchor) (v anchor) (hv anchor)
      (hb anchor) (hs anchor) p hpanchor (hnov anchor)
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
  have hF0 : F (0,0)=p := by ext <;> simp [F,chart,affine]
  have hpointwise : ∀ i, (0 : Plane) ∈ F ⁻¹' P i → ∃ U : Set Plane,
      IsOpen U ∧ (0 : Plane) ∈ U ∧
        U ∩ frontier (F ⁻¹' P i) = U ∩ {z : Plane | z.2=0} := by
    intro i hi
    have hpi : p ∈ P i := by
      change F (0,0) ∈ P i at hi
      rwa [hF0] at hi
    have hfrontdis : Disjoint (frontier (P i)) (interior (P anchor)) := by
      by_cases he : i=anchor
      · subst i
        exact Set.disjoint_left.mpr (fun x hf hx => by
          rw [(hc anchor).frontier_eq] at hf; exact hf.2 hx)
      · have hdi := (hdis he).closure_left isOpen_interior
        rw [hreg i] at hdi
        exact hdi.mono_left (by rw [(hc i).frontier_eq]; exact fun x hx => hx.1)
    have hpf : p ∈ frontier (P i) := by
      rw [(hc i).frontier_eq]
      refine ⟨hpi,?_⟩
      intro hint
      by_cases he : i=anchor
      · subst i
        rw [(hc anchor).frontier_eq] at hpanchor
        exact hpanchor.2 hint
      · have hdi := (hdis (Ne.symm he)).closure_left isOpen_interior
        rw [hreg anchor] at hdi
        have hpA : p ∈ P anchor := by rw [(hc anchor).frontier_eq] at hpanchor; exact hpanchor.1
        exact Set.disjoint_left.mp hdi hpA hint
    obtain ⟨c,d,hcd,hseg,s,hs0,hs1,heQ,M,hM,hpM,hMline⟩ :=
      raw_straight_at_point (P i) (hn i) (v i) (hv i) (hb i) (hs i) p hpf (hnov i)
    have hdet := no_transverse_crossing (P anchor) (frontier (P i)) hanchor hfrontdis
      a b c d p hab t s ht0 ht1 hs0 hs1 heP heQ hseg N hN hpN hpanchor hNline
    have hym : (F.symm c).2 = (F.symm d).2 := by
      change (u.1*(c.2-p.2)-u.2*(c.1-p.1))/det u Ju =
        (u.1*(d.2-p.2)-u.2*(d.1-p.1))/det u Ju
      congr 1
      dsimp [det,u] at hdet ⊢
      nlinarith
    have he0 : GeometricSubdivision.edgePoint (F.symm c) (F.symm d) s = 0 := by
      apply F.injective
      change affine p u Ju (GeometricSubdivision.edgePoint (F.symm c) (F.symm d) s) = _
      rw [affine_edgePoint]
      change GeometricSubdivision.edgePoint (F (F.symm c)) (F (F.symm d)) s = F (0,0)
      rw [F.apply_symm_apply,F.apply_symm_apply,heQ,hF0]
    have hc0 : (F.symm c).2 = 0 := by
      have he := congrArg Prod.snd he0
      dsimp [GeometricSubdivision.edgePoint] at he
      rw [← hym] at he
      nlinarith
    have hd0 : (F.symm d).2 = 0 := hym.symm.trans hc0
    have himage : F '' edgeSet (F.symm c) (F.symm d) = edgeSet c d := by
      change affine p u Ju '' edgeSet (F.symm c) (F.symm d) = _
      rw [affine_image_edge]
      change edgeSet (F (F.symm c)) (F (F.symm d)) = _
      rw [F.apply_symm_apply,F.apply_symm_apply]
    have hline : (F ⁻¹' M) ∩ frontier (F ⁻¹' P i) =
        (F ⁻¹' M) ∩ edgeSet (F.symm c) (F.symm d) := by
      rw [← F.preimage_frontier]
      ext z
      apply and_congr_right
      intro hz
      have he := Set.ext_iff.mp hMline (F z)
      rw [← himage] at he
      have hm : F z ∈ M := hz
      simpa only [mem_inter_iff,hm,true_and,mem_preimage,F.injective.mem_set_image] using he
    exact horizontal_neighborhood (F ⁻¹' P i) (F.symm c) (F.symm d)
      (fun he => hcd (F.symm.injective he)) hc0 hd0 s hs0 hs1 he0
      (F ⁻¹' M) (F.isOpen_preimage.mpr hM) (by change F (0,0) ∈ M; rwa [hF0]) hline
  obtain ⟨r,hr,hline,habs⟩ := uniform_straight_chart (fun i => F ⁻¹' P i)
    (fun i => (hc i).preimage F.continuous) hpointwise
  refine ⟨F,hF0,r,hr,?_,?_⟩
  · intro i hi
    apply hline i
    change F (0,0) ∈ P i
    rwa [hF0]
  · intro i hi
    apply habs i
    change F (0,0) ∉ P i
    rwa [hF0]

/-- Exactly two owners follow from the raw boundary data at any nonvertex
boundary point. No common-chart certificate is an input. -/
theorem raw_boundaries_exactly_two {I : Type*} [Fintype I]
    (P : I → Set Plane) (hc : ∀ i, IsClosed (P i))
    (hreg : ∀ i, closure (interior (P i)) = P i)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hcover : (⋃ i, P i) = univ)
    (n : I → ℕ) (hn : ∀ i, 3 ≤ n i) (v : ∀ i, Fin (n i) → Plane)
    (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (P i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i, ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧ (x=v i l ∨ x=v i (ProblemStatement.next l)))
    (p : Plane) (hnov : ∀ i k, p ≠ v i k)
    (anchor : I) (hanchor : ProblemStatement.SimplePolygon (P anchor))
    (hpanchor : p ∈ frontier (P anchor)) :
    ∃ i j : I, i ≠ j ∧ ∀ k, p ∈ P k ↔ k=i ∨ k=j := by
  obtain ⟨F,hF0,r,hr,hline,habs⟩ := raw_boundaries_common_chart P hc hreg hdis
    n hn v hv hb hs p hnov anchor hanchor hpanchor
  have hc' (i : I) : IsClosed (F ⁻¹' P i) := (hc i).preimage F.continuous
  have hreg' (i : I) : closure (interior (F ⁻¹' P i)) = F ⁻¹' P i := by
    rw [← F.preimage_interior,← F.preimage_closure,hreg i]
  have hdis' : Pairwise (fun i j => Disjoint (interior (F ⁻¹' P i)) (interior (F ⁻¹' P j))) := by
    intro i j hij
    rw [← F.preimage_interior,← F.preimage_interior]
    exact Set.disjoint_left.mpr (fun z hzi hzj => Set.disjoint_left.mp (hdis hij) hzi hzj)
  have hcover' : (⋃ i, F ⁻¹' P i) = univ := by
    ext z
    simp only [mem_iUnion,mem_preimage,mem_univ,iff_true]
    have hmem : F z ∈ ⋃ i, P i := by rw [hcover]; trivial
    exact mem_iUnion.mp hmem
  have hl' : ∀ i, (0 : Plane) ∈ F ⁻¹' P i → LocalSectors.box r ∩ frontier (F ⁻¹' P i) =
      LocalSectors.box r ∩ {z : Plane | z.2=0} := by
    intro i hi
    apply hline i
    change F (0,0) ∈ P i at hi
    rwa [hF0] at hi
  have ha' : ∀ i, (0 : Plane) ∉ F ⁻¹' P i → Disjoint (LocalSectors.box r) (F ⁻¹' P i) := by
    intro i hi
    apply habs i
    intro hpi
    apply hi
    change F (0,0) ∈ P i
    rwa [hF0]
  obtain ⟨i,j,hij,hlabels,_,_⟩ := CommonEdgeOwners.exactly_two_at_common_chart
    (fun i => F ⁻¹' P i) hc' hreg' hdis' hcover' hr hl' ha'
  refine ⟨i,j,hij,?_⟩
  intro k
  have he := hlabels k
  change (F (0,0) ∈ P k ↔ _) at he
  simpa only [hF0] using he

end
end PolygonDissection.CommonStraightChart

#print axioms PolygonDissection.CommonStraightChart.raw_straight_at_point

#print axioms PolygonDissection.CommonStraightChart.uniform_straight_chart

#print axioms PolygonDissection.CommonStraightChart.scalar_endpoints_straddle

#print axioms PolygonDissection.CommonStraightChart.horizontal_neighborhood

#print axioms PolygonDissection.CommonStraightChart.raw_boundaries_common_chart

#print axioms PolygonDissection.CommonStraightChart.raw_boundaries_exactly_two
