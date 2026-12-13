import PolygonDissection.InteriorScopeArrangement
import PolygonDissection.RayParityPlane

namespace PolygonDissection.InteriorScope
open Set ProblemStatement
noncomputable section

/-- The bands of a finite sweep, ordered from left to right. -/
private structure Band (B : Finset ℝ) (l r : ℝ) : Prop where
  left : l ∈ B
  right : r ∈ B
  lt : l < r
  gap : ∀ t ∈ B, ¬ (l < t ∧ t < r)

private theorem Band.same {B : Finset ℝ} {a b c d x : ℝ}
    (p : Band B a b) (q : Band B c d) (hp : x ∈ Ioo a b) (hq : x ∈ Ioo c d) :
    a = c ∧ b = d := by
  have L := p.gap _ q.left
  have R := p.gap _ q.right
  have L' := q.gap _ p.left
  have R' := q.gap _ p.right
  rcases hp with ⟨_,_⟩; rcases hq with ⟨_,_⟩
  exact ⟨le_antisymm (le_of_not_gt fun g => L' ⟨g,by linarith⟩) (le_of_not_gt fun g => L ⟨g,by linarith⟩),
    le_antisymm (le_of_not_gt fun g => R ⟨by linarith,g⟩) (le_of_not_gt fun g => R' ⟨by linarith,g⟩)⟩

private theorem Band.inside {B : Finset ℝ} {l r a b x : ℝ} (band : Band B l r)
    (ha : a ∈ B) (hb : b ∈ B) (hx : x ∈ Ioo l r) (hu : x ∈ uIcc a b) :
    Icc l r ⊆ uIcc a b := by
  have ga := band.gap _ ha
  have gb := band.gap _ hb
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hu ⊢
    exact Icc_subset_Icc (le_of_not_gt fun g => ga ⟨g,hu.1.trans_lt hx.2⟩)
      (le_of_not_gt fun g => gb ⟨hx.1.trans_le hu.2,g⟩)
  · rw [uIcc_of_ge h] at hu ⊢
    exact Icc_subset_Icc (le_of_not_gt fun g => gb ⟨g,hu.1.trans_lt hx.2⟩)
      (le_of_not_gt fun g => ga ⟨hx.1.trans_le hu.2,g⟩)

private theorem band_at {B : Finset ℝ} {a b x : ℝ} (ha : a ∈ B) (hb : b ∈ B)
    (hx : x ∈ uIcc a b) (miss : x ∉ B) : ∃ l r, Band B l r ∧ x ∈ Ioo l r := by
  let left := B.filter (· ≤ x)
  let right := B.filter (x ≤ ·)
  have low : left.Nonempty := by
    rcases le_total a b with h | h
    · exact ⟨a,Finset.mem_filter.mpr ⟨ha, (uIcc_of_le h ▸ hx).1⟩⟩
    · exact ⟨b,Finset.mem_filter.mpr ⟨hb, (uIcc_of_ge h ▸ hx).1⟩⟩
  have high : right.Nonempty := by
    rcases le_total a b with h | h
    · exact ⟨b,Finset.mem_filter.mpr ⟨hb,(uIcc_of_le h ▸ hx).2⟩⟩
    · exact ⟨a,Finset.mem_filter.mpr ⟨ha,(uIcc_of_ge h ▸ hx).2⟩⟩
  let l := left.max' low
  let r := right.min' high
  have hl := Finset.mem_filter.mp (left.max'_mem low)
  have hr := Finset.mem_filter.mp (right.min'_mem high)
  have lx : l < x := lt_of_le_of_ne hl.2 (fun eq => miss (eq ▸ hl.1))
  have xr : x < r := lt_of_le_of_ne hr.2 (fun eq => miss (eq.symm ▸ hr.1))
  refine ⟨l,r,⟨hl.1,hr.1,lx.trans xr,?_⟩,lx,xr⟩
  intro t ht between
  rcases le_total t x with h | h
  · exact between.1.not_le (Finset.le_max' left t (Finset.mem_filter.mpr ⟨ht,h⟩))
  · exact between.2.not_le (Finset.min'_le right t (Finset.mem_filter.mpr ⟨ht,h⟩))

/-- This graph is independent of dissection data. Vertices may include
isolated points; different unordered edges meet only at their ends. -/
structure SegmentGraph (K : Set Plane) where
  verts : Finset Plane
  graph : SimpleGraph verts
  support : K = (verts : Set Plane) ∪
    ⋃ (p : verts) (q : verts) (_ : graph.Adj p q), segment ℝ (p : Plane) (q : Plane)
  proper : ∀ {p q : verts}, graph.Adj p q → ∀ {z : verts},
    (z : Plane) ∈ segment ℝ (p : Plane) (q : Plane) → z = p ∨ z = q
  embedded : ∀ {p q r s : verts}, graph.Adj p q → graph.Adj r s →
    ∀ x ∈ segment ℝ (p : Plane) (q : Plane) ∩ segment ℝ (r : Plane) (s : Plane),
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) ∨
      ((x = p ∨ x = q) ∧ (x = r ∨ x = s))

private theorem shear_injective_segment (L : Plane →ₗ[ℝ] ℝ) {p q : Plane}
    (hne : p = q ∨ L p ≠ L q) : InjOn L (segment ℝ p q) := by
  rcases hne with rfl | h
  · simp
  · intro x hx y hy eq
    rw [segment_eq_image] at hx hy
    obtain ⟨s,_,rfl⟩ := hx
    obtain ⟨t,_,rfl⟩ := hy
    simp only [map_add,map_smul,smul_eq_mul] at eq
    have he : (s-t)*(L q-L p) = 0 := by linarith only [eq]
    rw [mul_eq_zero] at he
    rw [sub_eq_zero.mp (he.resolve_right (sub_ne_zero.mpr h.symm))]

private theorem image_interval (L : Plane →ₗ[ℝ] ℝ) (p q : Plane) :
    L '' segment ℝ p q = uIcc (L p) (L q) := by
  rw [← segment_eq_uIcc]
  exact image_segment ℝ L.toAffineMap p q

theorem segment_graph {n : ℕ} (a b : Fin n → Plane) :
    Nonempty (SegmentGraph (⋃ i, segment ℝ (a i) (b i))) := by
  classical
  let S (i : Fin n) := segment ℝ (a i) (b i)
  let N := {i : Fin n // a i ≠ b i}
  obtain ⟨c,hc⟩ := RayParityPlane.exists_nonvertical (fun i : N => a i)
    (fun i : N => b i) (fun i => i.property)
  let L : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + c • LinearMap.snd ℝ ℝ ℝ
  have inj (i) : InjOn L (S i) := shear_injective_segment L
    (by by_cases h : a i = b i; exact Or.inl h; exact Or.inr (hc ⟨i,h⟩))
  let J := {ij : Fin n × Fin n // (S ij.1 ∩ S ij.2).Nonempty}
  choose start stop clips using fun ij : J => segment_clip (a ij.val.1) (b ij.val.1)
    (S ij.val.2) (by rw [show S ij.val.2 = segment ℝ (a ij.val.2) (b ij.val.2) from rfl, segment_eq_image]; exact (isCompact_Icc.image (by fun_prop)).isClosed) (convex_segment ..) ij.property
  let B := Finset.univ.image (L ∘ a) ∪ Finset.univ.image (L ∘ b) ∪
    Finset.univ.image (L ∘ start) ∪ Finset.univ.image (L ∘ stop)
  have marks (i) : L (a i) ∈ B ∧ L (b i) ∈ B := by
    simp [B,Finset.mem_image,Function.comp_def]
  have ends (j : J) : L (start j) ∈ B ∧ L (stop j) ∈ B := by
    simp [B,Finset.mem_image,Function.comp_def]
  let Vset := ⋃ i, S i ∩ L ⁻¹' (B : Set ℝ)
  have fin : Vset.Finite := finite_iUnion fun i =>
    (B.finite_toSet.subset (image_subset_iff.mpr (fun _ h => h.2))).of_finite_image
      ((inj i).mono inter_subset_left)
  let V := fin.toFinset
  have marked {x : Plane} : x ∈ V ↔ (∃ i, x ∈ S i) ∧ L x ∈ B := by
    simp [V,Vset,mem_iUnion,exists_and_right]
  let up (p q : ↥V) := Band B (L p) (L q) ∧ ∃ i, (p : Plane) ∈ S i ∧ (q : Plane) ∈ S i
  let G : SimpleGraph ↥V := SimpleGraph.fromRel up
  have supportUp {p q : ↥V} (h : up p q) : ∃ i, segment ℝ (p : Plane) (q : Plane) ⊆ S i := by
    obtain ⟨i,hp,hq⟩ := h.2
    exact ⟨i,(convex_segment ..).segment_subset hp hq⟩
  have pick {i : Fin n} {t : ℝ} (ht : t ∈ B) (h : t ∈ L '' S i) :
      ∃ p : ↥V, (p : Plane) ∈ S i ∧ L p = t := by
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨⟨x,marked.mpr ⟨⟨i,hx⟩,ht⟩⟩,hx,rfl⟩
  have onEnds {p q : ↥V} (h : up p q) {x} (hx : x ∈ segment ℝ (p : Plane) (q : Plane))
      (cut : L x ∈ B) : x = p ∨ x = q := by
    obtain ⟨i,hs⟩ := supportUp h
    have val := image_interval L p q ▸ mem_image_of_mem L hx
    rw [uIcc_of_le h.1.lt.le] at val
    have gap := h.1.gap _ cut
    have eq : L x = L p ∨ L x = L q := by
      by_cases e : L x = L p
      · exact Or.inl e
      · exact Or.inr (le_antisymm val.2 (le_of_not_gt fun g => gap ⟨lt_of_le_of_ne val.1 (Ne.symm e),g⟩))
    exact eq.imp (inj i (hs hx) (hs (left_mem_segment ..))) (inj i (hs hx) (hs (right_mem_segment ..)))
  have crossing {p q r s : ↥V} (h : up p q) (k : up r s) {x}
      (hx : x ∈ segment ℝ (p : Plane) (q : Plane)) (hy : x ∈ segment ℝ (r : Plane) (s : Plane))
      (uncut : L x ∉ B) : p = r ∧ q = s := by
    have inner {u v : ↥V} (H : up u v) (mem : x ∈ segment ℝ (u : Plane) v) :
        L x ∈ Ioo (L u) (L v) := by
      have inc := image_interval L u v ▸ mem_image_of_mem L mem
      rw [uIcc_of_le H.1.lt.le] at inc
      exact ⟨lt_of_le_of_ne inc.1 (fun e => uncut (e ▸ H.1.left)),
        lt_of_le_of_ne inc.2 (fun e => uncut (e.symm ▸ H.1.right))⟩
    obtain ⟨el,er⟩ := h.1.same k.1 (inner h hx) (inner k hy)
    obtain ⟨i,hi⟩ := supportUp h
    obtain ⟨j,hj⟩ := supportUp k
    let pair : J := ⟨(i,j),x,hi hx,hj hy⟩
    have eq : L '' (S i ∩ S j) = uIcc (L (start pair)) (L (stop pair)) := by
      rw [clips pair,image_interval]
    have inc := h.1.inside (ends pair).1 (ends pair).2 (inner h hx)
      (eq ▸ mem_image_of_mem L (show x ∈ S i ∩ S j from ⟨hi hx,hj hy⟩))
    have ident {v w : ↥V} (vi : (v : Plane) ∈ S i) (wj : (w : Plane) ∈ S j)
        (vv : L v = L w) (band : L v ∈ Icc (L p) (L q)) : v = w := by
      obtain ⟨z,hz,ze⟩ := (eq.symm ▸ inc band : L v ∈ L '' (S i ∩ S j))
      exact Subtype.ext ((inj i vi hz.1 ze.symm).trans (inj j hz.2 wj (ze.trans vv)))
    exact ⟨ident (hi (left_mem_segment ..)) (hj (left_mem_segment ..)) el ⟨le_rfl,h.1.lt.le⟩,
      ident (hi (right_mem_segment ..)) (hj (right_mem_segment ..)) er ⟨h.1.lt.le,le_rfl⟩⟩
  refine ⟨⟨V,G,?_,?_,?_⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases ht : L x ∈ B
      · exact Or.inl (marked.mpr ⟨⟨i,hi⟩,ht⟩)
      right
      have val := image_interval L (a i) (b i) ▸ mem_image_of_mem L hi
      obtain ⟨l,r,band,hrange⟩ := band_at (marks i).1 (marks i).2 val ht
      have inc := band.inside (marks i).1 (marks i).2 hrange val
      rw [← image_interval] at inc
      obtain ⟨p,hp,lp⟩ := pick band.left (inc ⟨le_rfl,band.lt.le⟩)
      obtain ⟨q,hq,lq⟩ := pick band.right (inc ⟨band.lt.le,le_rfl⟩)
      have hu : up p q := ⟨lp.symm ▸ lq.symm ▸ band,i,hp,hq⟩
      have adj : G.Adj p q := ⟨fun eq => hu.1.lt.ne (congrArg (fun z : ↥V => L z) eq), Or.inl hu⟩
      have mem : L x ∈ L '' segment ℝ (p : Plane) q := by
        rw [image_interval,lp,lq,uIcc_of_le band.lt.le]; exact ⟨hrange.1.le,hrange.2.le⟩
      obtain ⟨z,hz,ze⟩ := mem
      have zx := inj i ((convex_segment ..).segment_subset hp hq hz) hi ze
      exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨adj,zx ▸ hz⟩⟩⟩
    · rintro (hv | h)
      · exact mem_iUnion.mpr (marked.mp hv).1
      obtain ⟨p,h⟩ := mem_iUnion.mp h
      obtain ⟨q,h⟩ := mem_iUnion.mp h
      obtain ⟨adj,hx⟩ := mem_iUnion.mp h
      rcases adj.2 with pq | qp
      · obtain ⟨i,hs⟩ := supportUp pq; exact mem_iUnion.mpr ⟨i,hs hx⟩
      · obtain ⟨i,hs⟩ := supportUp qp; exact mem_iUnion.mpr ⟨i,hs (segment_symm ℝ (p : Plane) (q : Plane) ▸ hx)⟩
  · intro p q adj z hz
    have cut := (marked.mp z.property).2
    rcases adj.2 with pq | qp
    · exact (onEnds pq hz cut).imp Subtype.ext Subtype.ext
    · exact ((onEnds qp (segment_symm ℝ (p : Plane) (q : Plane) ▸ hz) cut).imp Subtype.ext Subtype.ext).symm
  · intro p q r s adj other x hx
    by_cases cut : L x ∈ B
    · have either {p q : ↥V} (h : G.Adj p q) (hz : x ∈ segment ℝ (p : Plane) q) :
          x = p ∨ x = q := by
        rcases h.2 with up | down
        · exact onEnds up hz cut
        · exact (onEnds down (segment_symm ℝ (p : Plane) (q : Plane) ▸ hz) cut).symm
      exact Or.inr (Or.inr ⟨either adj hx.1,either other hx.2⟩)
    · rcases adj.2 with pq | qp <;> rcases other.2 with rs | sr
      · exact Or.inl (crossing pq rs hx.1 hx.2 cut)
      · exact Or.inr (Or.inl (crossing pq sr hx.1 (segment_symm ℝ (r : Plane) (s : Plane) ▸ hx.2) cut))
      · exact Or.inr (Or.inl (crossing qp rs (segment_symm ℝ (p : Plane) (q : Plane) ▸ hx.1) hx.2 cut).symm)
      · exact Or.inl (crossing qp sr (segment_symm ℝ (p : Plane) (q : Plane) ▸ hx.1) (segment_symm ℝ (r : Plane) (s : Plane) ▸ hx.2) cut).symm

end
end PolygonDissection.InteriorScope

#print axioms PolygonDissection.InteriorScope.segment_graph
