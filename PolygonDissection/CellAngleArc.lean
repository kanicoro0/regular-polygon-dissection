import PolygonDissection.CellIncidence

/-! Local angular arc supply, using the existing raw cells and left-side
germs. No angular sector chart is rebuilt. Draft, not yet checked. -/
namespace PolygonDissection.CellAngleArc
open Set
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder CellOrientation DirectedCells CellIncidence
open RegularClosedFromSectors

noncomputable section

theorem edgePoint_subsegment (a b : Plane) (u w t : ℝ) :
    edgePoint (edgePoint a b u) (edgePoint a b w) t =
      edgePoint a b (u+t*(w-u)) := by
  apply Prod.ext <;> dsimp [edgePoint] <;> ring

theorem inside_parameter (u w t : ℝ) (hu : 0≤u) (hw : w≤1)
    (huw : u<w) (ht : 0<t) (ht1 : t<1) :
    0<u+t*(w-u) ∧ u+t*(w-u)<1 := by
  have hpos := mul_pos ht (sub_pos.mpr huw)
  have hrest := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr huw)
  constructor <;> nlinarith

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}

/-- The stored directed midpoint germ and the already proved raw edge
side constancy supply the same germ at every strict cell parameter.
This is a statement about the existing D, not a new choice of its
orientation. -/
theorem directed_left_all (D : Data n v s Q) (V : Finset Plane)
    (hn : ∀ i, 3≤n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i)=⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k≠l → ∀ x ∈ ProblemStatement.edge (v i) k ∩
        ProblemStatement.edge (v i) l,
        (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧
        (x=v i l ∨ x=v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t∈s i k ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t∈V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i))=Q i)
    (d : Occurrence n s) (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    SideAt (Q d.1) (D.start d) (D.finish d)
      (edgePoint (D.start d) (D.finish d) t) true := by
  let a := v d.1 d.2.1
  let b := v d.1 (ProblemStatement.next d.2.1)
  let u := lower d.2.2
  let w := upper d.2.2
  have huw : u<w := d.2.2.property.1
  have hu : 0≤u := ((hex d.1 d.2.1 u).mp d.2.2.val.1.property).1
  have hw : w≤1 := ((hex d.1 d.2.1 w).mp d.2.2.val.2.property).2.1
  obtain ⟨l,hl⟩ := raw_edge_side (Q d.1) (v d.1)
    (hn d.1) (hv d.1) (hb d.1) (hs d.1) (hc d.1) (hreg d.1) d.2.1
  have hbase (z : ℝ) (hz : 0<z) (hz1 : z<1) :
      SideAt (Q d.1) (edgePoint a b u) (edgePoint a b w)
        (edgePoint (edgePoint a b u) (edgePoint a b w) z) l := by
    rw [edgePoint_subsegment]
    have hpar := inside_parameter u w z hu hw huw hz hz1
    exact sideAt_subsegment (Q d.1) a b _ u w huw l
      (hl _ hpar.1 hpar.2)
  have hm : SideAt (Q d.1) (D.start d) (D.finish d)
      (edgePoint (D.start d) (D.finish d) (1/2)) true :=
    D.left_germ d.1 d.2
  have hne : D.start d≠D.finish d := D.nondegenerate d.1 d.2
  cases h : D.forward d.1
  · have hstart : D.start d=edgePoint a b w := by
      simp [Data.start,directedStart,h,endPoint,a,b,w]
    have hfinish : D.finish d=edgePoint a b u := by
      simp [Data.finish,directedEnd,h,startPoint,keyPoint,startKey,a,b,u]
    rw [hstart,hfinish] at hm hne ⊢
    have hrev (z : ℝ) (hz : 0<z) (hz1 : z<1) :
        SideAt (Q d.1) (edgePoint a b w) (edgePoint a b u)
          (edgePoint (edgePoint a b w) (edgePoint a b u) z) (!l) := by
      have hh := sideAt_reverse (Q d.1) (edgePoint a b u) (edgePoint a b w)
        _ l (hbase (1-z) (by linarith) (by linarith))
      have he : edgePoint (edgePoint a b u) (edgePoint a b w) (1-z) =
          edgePoint (edgePoint a b w) (edgePoint a b u) z := by
        apply Prod.ext <;> dsimp [edgePoint] <;> ring
      rwa [he] at hh
    have he := sideAt_unique (Q d.1) _ _ (1/2) hne (!l) true
      (hrev _ (by norm_num) (by norm_num)) hm
    rw [← he]
    exact hrev t ht ht1
  · have hstart : D.start d=edgePoint a b u := by
      simp [Data.start,directedStart,h,startPoint,keyPoint,startKey,a,b,u]
    have hfinish : D.finish d=edgePoint a b w := by
      simp [Data.finish,directedEnd,h,endPoint,a,b,w]
    rw [hstart,hfinish] at hm hne ⊢
    have he := sideAt_unique (Q d.1) _ _ (1/2) hne l true
      (hbase _ (by norm_num) (by norm_num)) hm
    rw [← he]
    exact hbase t ht ht1

/-- The open arc lies in the piece if it avoids the frontier and
starts on its left side. The parameterization may be any continuous
curve; in application it is a small circle through the outgoing ray.
No distinction between acute, reflex, and flat sectors is needed. -/
theorem arc_inside (P : Set Plane) (a b : Plane) (γ : ℝ → Plane) (θ : ℝ)
    (hc : IsClosed P) (hγ : Continuous γ) (hθ : 0<θ)
    (hleft : SideAt P a b (γ 0) true)
    (havoid : ∀ t, 0<t → t<θ → γ t∉frontier P)
    (hpositive : ∀ t, 0<t → t<θ → t<1 → 0<signedLine a b (γ t)) :
    ∀ t, 0<t → t<θ → γ t∈interior P := by
  let S := γ '' Ioo (0:ℝ) θ
  have hS : IsPreconnected S := isPreconnected_Ioo.image _ hγ.continuousOn
  have hdis : Disjoint S (frontier P) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨t,ht,rfl⟩ hx
    exact havoid t ht.1 ht.2 hx
  obtain ⟨U,hU,h0,hside⟩ := hleft
  have h0' : (0:ℝ)∈γ ⁻¹' U := h0
  obtain ⟨e,he,heU⟩ := Metric.isOpen_iff.mp (hU.preimage hγ) 0 h0'
  let t := min (e/2) (min (θ/2) (1/2:ℝ))
  have ht : 0<t := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hte : t<e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htθ : t<θ := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have ht1 : t<1 := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have htU : γ t∈U := by
    apply heU
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact hte
  have htI : γ t∈interior P := (hside _ htU).mpr (hpositive _ ht htθ ht1)
  rcases side_dichotomy P S hc hS hdis with hin|hout
  · intro z hz hzθ
    exact hin ⟨z,⟨hz,hzθ⟩,rfl⟩
  · exact (hout ⟨t,⟨ht,htθ⟩,rfl⟩ (interior_subset htI)).elim

/-- An interior point of one region is on no raw boundary cell,
including its own. This is the geometric no-intervening-ray
consequence once an open angular arc has been shown interior. -/
theorem interior_avoids_raw (V : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t∈s i k ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t∈V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i))=Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (i : I) (x : Plane) (hx : x∈interior (Q i)) (d : Occurrence n s) :
    x∉occurrenceSet v s d := by
  intro hd
  have hf := cell_boundary V hb hex d hd
  by_cases he : d.1=i
  · rw [he,(hc i).frontier_eq] at hf
    exact hf.2 hx
  · have hm := hf
    rw [(hc d.1).frontier_eq] at hm
    have hh := overlap_boundary (Q := Q) hc hreg hdis
      (Ne.symm he) (interior_subset hx) hm.1
    rw [(hc i).frontier_eq] at hh
    exact hh.2 hx

end
end PolygonDissection.CellAngleArc
