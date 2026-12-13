import PolygonDissection.Research.RowGraph.RadialSectors

/-! # Exactly the adjacent chords are exposed

On a supporting line the disk inequality becomes t(1-t) ≥ 0.
Equality recovers the two endpoints, including for arbitrarily
short sides.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open Filter Topology

theorem outside {p q : Plane} {X : Set Plane} (hp : p ∈ interior X) :
    ∃ t : ℝ, 0 < t ∧ (1+t) • p + (-t) • q ∈ X := by
  let f (t : ℝ) := (1+t) • p + (-t) • q
  have cont : Continuous f := by unfold f; fun_prop
  have h0 : X ∈ nhds (f 0) := by simpa [f] using mem_interior_iff_mem_nhds.mp hp
  have h : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), f t ∈ X :=
    (cont.continuousAt.eventually_mem h0).filter_mono nhdsWithin_le_nhds
  have k : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), (0:ℝ) < t := self_mem_nhdsWithin
  exact (k.and h).exists

theorem frontier_iff (ha : a ≠ 0) (h : 3 ≤ n) (p : Plane) :
    p ∈ frontier (polygon c a n) ↔
      p ∈ polygon c a n ∧ ∃ i : Fin n, wall c a i p = 1 := by
  rw [frontier,(compact ..).isClosed.closure_eq,Set.mem_diff]
  apply and_congr_right
  intro hp
  constructor
  · contrapose!
    intro no
    exact inside ha h fun i => lt_of_le_of_ne (wall_le ha h i hp) (no i)
  rintro ⟨i,eq⟩ inn
  obtain ⟨t,pos,mem⟩ := outside (q := pt c) inn
  have lt := wall_le ha h i mem
  rw [wall_affine _ _ _ _ _ (by ring : (1+t)+(-t) = 1),eq,
    show wall c a i (pt c) = 0 by simp [wall,normal,frame]] at lt
  linarith

theorem chord_norm {u : ℂ} (hu : ‖u‖ = 1) (t : ℝ) :
    ‖(↑(1-t):ℂ) + (t:ℂ)*u‖ ^ 2 = 1 - 2*(1-u.re)*(t*(1-t)) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im]
  linear_combination t^2 * unit_sum hu

theorem line_disk {u z : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im)
    (hz : ‖z‖ ≤ 1) (line : normal u z = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (↑(1-t):ℂ) + (t:ℂ)*u ∧
      (‖z‖ = 1 → t = 0 ∨ t = 1) := by
  let t := z.im / u.im
  obtain ⟨p,q⟩ := expand (z := z) hs
  rw [line,← eq_sub_iff_add_eq] at q
  rw [q] at p
  have norm : ‖z‖ ^ 2 = 1 - 2*(1-u.re)*(t*(1-t)) :=
    (congrArg (fun v => ‖v‖^2) p).trans (chord_norm hu t)
  have pos : 0 < 2*(1-u.re) := mul_pos two_pos (sub_pos.mpr (unit_re_lt hu hs))
  have le : 0 ≤ t*(1-t) := by
    apply nonneg_of_mul_nonneg_right _ pos
    nlinarith [norm_nonneg z]
  refine ⟨t,by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg (1-t)],p,?_⟩
  intro e
  have eq : t*(1-t) = 0 := by
    apply mul_left_cancel₀ pos.ne'
    rw [e] at norm
    linarith
  exact (mul_eq_zero.mp eq).imp_right (fun a => (sub_eq_zero.mp a).symm)

theorem on_wall (ha : a ≠ 0) (h : 3 ≤ n) {p : Plane}
    (i : Fin n) (hp : p ∈ polygon c a n) (eq : wall c a i p = 1) :
    p ∈ edge (vertex c a n) i ∧
      (‖frame c a i p‖ = 1 → p = vertex c a n i ∨ p = vertex c a n (ProblemStatement.next i)) := by
  obtain ⟨t,lo,hi,w,endpt⟩ := line_disk (rot_norm _) (step_pos h) (norm_le ha i hp) eq
  have z := radial_triangle ha i w
  rw [sub_add_cancel,sub_self,zero_smul,add_zero] at z
  refine ⟨⟨1-t,t,sub_nonneg.mpr hi,lo,sub_add_cancel ..,z.symm⟩,?_⟩
  intro hn
  rcases endpt hn with rfl|rfl <;> simp [z]

theorem edge_wall (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) {p : Plane}
    (hp : p ∈ edge (vertex c a n) i) :
    p ∈ polygon c a n ∧ wall c a i p = 1 := by
  obtain ⟨x,y,hx,hy,sum,rfl⟩ := hp
  refine ⟨convex c a n (vertex_mem c a i) (vertex_mem c a _) hx hy sum,?_⟩
  rw [wall_affine c a i _ _ sum,wall_first ha,wall_second ha h,mul_one,mul_one,sum]

theorem frontier_eq (c : ℂ) (ha : a ≠ 0) (h : 3 ≤ n) :
    frontier (polygon c a n) = ⋃ i, edge (vertex c a n) i := by
  ext x
  rw [frontier_iff ha h,Set.mem_iUnion]
  constructor
  · rintro ⟨hp,i,eq⟩
    exact ⟨i,(on_wall ha h i hp eq).1⟩
  rintro ⟨i,hi⟩
  have e := edge_wall ha h _ hi
  exact ⟨e.1,i,e.2⟩

theorem vertex_on_wall (ha : a ≠ 0) (h : 3 ≤ n) {i j : Fin n}
    (eq : wall c a i (vertex c a n j) = 1) :
    j = i ∨ j = ProblemStatement.next i :=
  ((on_wall ha h i (vertex_mem c a j) eq).2 (frame_unit ha c i j)).imp
    (fun e => vertex_injective ha c n e) (fun e => vertex_injective ha c n e)

theorem both_on_wall (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) {p q : Plane}
    (hp : p ∈ polygon c a n) (hq : q ∈ polygon c a n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (sum : x + y = 1)
    (sat : wall c a i (x • p + y • q) = 1) : wall c a i p = 1 ∧ wall c a i q = 1 := by
  rw [wall_affine _ _ _ _ _ sum] at sat
  have bp := wall_le ha h i hp
  have bq := wall_le ha h i hq
  constructor
  · exact bp.antisymm (le_of_mul_le_mul_left (by nlinarith only [sat,sum,hy,bq]) hx)
  exact bq.antisymm (le_of_mul_le_mul_left (by nlinarith only [sat,sum,hx,bp]) hy)

theorem common_endpoint (ha : a ≠ 0) (h : 3 ≤ n) {i j : Fin n} (ne : i ≠ j)
    {p : Plane} (hi : p ∈ edge (vertex c a n) i) (hj : p ∈ edge (vertex c a n) j) :
    p = vertex c a n i ∨ p = vertex c a n (ProblemStatement.next i) := by
  obtain ⟨x,y,hx,hy,sum,rfl⟩ := hi
  rcases hx.eq_or_lt with e|pos
  · rw [← e,zero_add] at sum
    exact .inr (by rw [← e,sum,zero_smul,one_smul,zero_add])
  rcases hy.eq_or_lt with e|pos'
  · rw [← e,add_zero] at sum
    exact .inl (by rw [← e,sum,zero_smul,one_smul,add_zero])
  have both := both_on_wall ha h j (vertex_mem c a i) (vertex_mem c a _) pos pos' sum
    (edge_wall ha h _ hj).2
  have e := (vertex_on_wall ha h both.1).resolve_left ne
  have f := (vertex_on_wall ha h both.2).resolve_right
    (by rw [← e]; exact SimplePolygonLocal.next_ne_self h i)
  exact (next_next h j ((congrArg ProblemStatement.next e.symm).trans f)).elim

theorem simple (c : ℂ) (ha : a ≠ 0) (h : 3 ≤ n) : SimplePolygon (polygon c a n) :=
  ⟨compact c a n,⟨_,center_inside c ha h⟩,n,h,vertex c a n,vertex_injective ha c n,
    frontier_eq c ha h,fun _ _ ne _ hx =>
      ⟨common_endpoint ha h ne hx.1 hx.2,common_endpoint ha h ne.symm hx.2 hx.1⟩⟩

end
end PolygonDissection.Research.RowGraph.RegularHull
