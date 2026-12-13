import PolygonDissection.Research.RowGraph.SideSupport

/-! # Covering a regular convex hull by radial triangles

A maximum of the real parts in the finitely many frames selects a
sector containing the specified point. The sign of its ordinate
selects the preceding or following side, also on a shared radius.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}


theorem convex (c a : ℂ) (n : ℕ) : Convex ℝ (polygon c a n) := convex_convexHull _ _

theorem compact (c a : ℂ) (n : ℕ) : IsCompact (polygon c a n) :=
  (Set.finite_range _).isCompact_convexHull

theorem vertex_mem (c a : ℂ) (i : Fin n) : vertex c a n i ∈ polygon c a n :=
  subset_convexHull ℝ _ ⟨i,rfl⟩

theorem center_mem (c a : ℂ) (h : 3 ≤ n) : pt c ∈ polygon c a n := by
  have hn : 0 < n := by omega
  have z : ∑ i : Fin n, step n ^ i.val = 0 :=
    (Fin.sum_univ_eq_sum_range _ _).trans ((step_primitive hn).geom_sum_eq_zero (by omega))
  have eq : ∑ i : Fin n, (n:ℝ)⁻¹ • vertex c a n i = pt c := by
    apply coord_injective
    rw [← Finset.smul_sum,coord_smul,coord_sum,coord_pt]
    simp only [vertex,radial,coord_pt,Finset.sum_add_distrib,← Finset.mul_sum,z,mul_zero,
      add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hn.ne')]
  rw [← eq]
  apply (convex ..).sum_mem _ _ (fun i _ => vertex_mem c a i)
  · intro i _
    positivity
  simp [nsmul_eq_mul,hn.ne']

theorem frame_prev (c a : ℂ) (i : Fin n) (p : Plane) :
    frame c a i p = step n * frame c a (ProblemStatement.next i) p := by
  rw [frame_next,← mul_assoc,mul_comm (step n),unit_cancel (u := step n) (rot_norm _),one_mul]

theorem first_half {u z : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im)
    (b : 0 ≤ z.im) (h : (conj u * z).re ≤ z.re) : (conj u * z).im ≤ 0 := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] at h ⊢
  have k := sub_pos.mpr (unit_re_lt hu hs)
  apply le_of_mul_le_mul_left _ k
  have f := mul_le_mul_of_nonneg_left h hs.le
  have g := congrArg (fun x => x*z.im) (unit_sum hu)
  dsimp at g
  nlinarith only [f,g,mul_nonneg k.le b]

theorem other_half {u z : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im)
    (b : z.im ≤ 0) (h : (u * z).re ≤ z.re) : 0 ≤ (u * z).im := by
  have p := first_half (z := conj z) hu hs (by simpa using b) (by rwa [← map_mul,Complex.conj_re])
  simpa only [← map_mul,Complex.conj_im,neg_nonpos] using p

theorem sector (h : 3 ≤ n) (c a : ℂ) (p : Plane) : ∃ i : Fin n,
    0 ≤ (frame c a i p).im ∧ (frame c a (ProblemStatement.next i) p).im ≤ 0 := by
  obtain ⟨i,_,best⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n => (frame c a i p).re) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  rcases le_total 0 (frame c a i p).im with pos|neg
  · have e := best (ProblemStatement.next i) (Finset.mem_univ _)
    rw [frame_next] at e
    exact ⟨i,pos,by rw [frame_next]; exact first_half (rot_norm _) (step_pos h) pos e⟩
  obtain ⟨j,rfl⟩ := (finRotate n).surjective i
  rw [SimplePolygonLocal.rotate_eq_next] at best neg
  have pre := best j (Finset.mem_univ _)
  rw [frame_prev c a j] at pre
  exact ⟨j,by rw [frame_prev]; exact other_half (rot_norm _) (step_pos h) neg pre,neg⟩

theorem expand {u z : ℂ} (hs : 0 < u.im) :
    z = (↑(-(conj u * z).im / u.im) : ℂ) + (↑(z.im / u.im) : ℂ) * u ∧
    -(conj u * z).im / u.im + z.im / u.im = normal u z := by
  constructor
  · apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    · field_simp
      ring
    simp [div_mul_cancel₀ _ hs.ne']
  simp only [normal,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

theorem triangle_mem {p q r : Plane} {X : Set Plane}
    (h : Convex ℝ X) (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (sum : x+y ≤ 1) :
    x • p + y • q + (1-(x+y)) • r ∈ X := by
  let f : Fin 3 → Plane := ![p,q,r]
  let w : Fin 3 → ℝ := ![x,y,1-(x+y)]
  have pos (j) (_ : j ∈ Finset.univ) : 0 ≤ w j := by
    fin_cases j
    · exact hx
    · exact hy
    exact sub_nonneg.mpr sum
  have mem (j) (_ : j ∈ Finset.univ) : f j ∈ X := by
    fin_cases j
    · exact hp
    · exact hq
    exact hr
  have eq : ∑ j, w j = 1 := by
    rw [Fin.sum_univ_three]
    exact add_sub_cancel _ _
  have h' := h.sum_mem pos eq mem
  rw [Fin.sum_univ_three] at h'
  exact h'

theorem radial_triangle (ha : a ≠ 0) (i : Fin n) {p : Plane} {x y : ℝ}
    (e : frame c a i p = (x:ℂ) + (y:ℂ)*step n) :
    p = x • vertex c a n i + y • vertex c a n (ProblemStatement.next i) +
      (1-(x+y)) • pt c := by
  apply coord_injective
  rw [frame_coord ha c i p,e,coord_add,coord_add,coord_smul,coord_smul,coord_smul,
    vertex,vertex,coord_pt,coord_pt,coord_pt,radial_next]
  push_cast
  ring

theorem mem_iff (ha : a ≠ 0) (h : 3 ≤ n) (p : Plane) :
    p ∈ polygon c a n ↔ ∀ i : Fin n, wall c a i p ≤ 1 := by
  refine ⟨fun hp i => wall_le ha h _ hp,?_⟩
  intro all
  obtain ⟨i,lo,hi⟩ := sector h c a p
  rw [frame_next] at hi
  obtain ⟨e,sum⟩ := expand (z := frame c a i p) (step_pos h)
  rw [radial_triangle ha i e]
  exact triangle_mem (convex c a n) (vertex_mem c a i) (vertex_mem c a (ProblemStatement.next i))
    (center_mem c a h)
    (div_nonneg (neg_nonneg.mpr hi) (step_pos h).le)
    (div_nonneg lo (step_pos h).le) (sum.trans_le (all i))

theorem inside (ha : a ≠ 0) (h : 3 ≤ n) {p : Plane}
    (lt : ∀ i : Fin n, wall c a i p < 1) : p ∈ interior (polygon c a n) := by
  let S (i : Fin n) := {x | wall c a i x < 1}
  have op : IsOpen (⋂ i, S i) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (continuous_wall c a i) continuous_const
  have sub : (⋂ i, S i) ⊆ polygon c a n := by
    intro x hx
    exact (mem_iff ha h _).mpr (fun i => (show wall c a i x < 1 from Set.mem_iInter.mp hx i).le)
  exact interior_maximal sub op (Set.mem_iInter.mpr lt)

theorem center_inside (c : ℂ) (ha : a ≠ 0) (h : 3 ≤ n) :
    pt c ∈ interior (polygon c a n) :=
  inside ha h (fun i => by simp [wall,normal,frame])

end
end PolygonDissection.Research.RowGraph.RegularHull
