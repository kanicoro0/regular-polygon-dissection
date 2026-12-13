import PolygonDissection.Research.RowGraph.ExposedSide

/-! # Intrinsic turns of the cyclic vertex sequence

The directed chord rotates by the common step. The local nonzero
determinant rules out local straightness at every listed vertex.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open EndpointGeometry LeafRigidCorners LeafTrueEdges DirectedAngle

theorem step_range (h : 3 ≤ n) : 0 < 2 / (n:ℝ) * π ∧ 2 / (n:ℝ) * π < π := by
  have t : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact ⟨by positivity,mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by positivity)).mpr t)⟩

theorem arg_step (h : 3 ≤ n) : (step n).arg = 2 / (n:ℝ) * π := by
  obtain ⟨lo,hi⟩ := step_range h
  rw [step,rot,Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self _).mpr ⟨by linarith,by linarith⟩

theorem gap (h : 3 ≤ n) {d : ℂ} (hd : d ≠ 0) :
    turn (step n * d) (-d) = π - 2 / (n:ℝ) * π := by
  obtain ⟨lo,hi⟩ := step_range h
  apply eq_of_phase (turn_range _ _) ⟨by linarith,by linarith⟩
  have hs : step n ≠ 0 := norm_ne_zero_iff.mp (by rw [step,rot_norm]; norm_num)
  rw [turn_coe,Complex.arg_mul_coe_angle hs hd,Complex.arg_neg_coe_angle hd,
    arg_step h,Real.Angle.coe_sub]
  abel

variable (c a)

def chord (i : Fin n) := vector (vertex c a n i) (vertex c a n (ProblemStatement.next i))

theorem chord_eq (i : Fin n) : chord c a i = radial a i * (step n - 1) := by
  rw [chord,vector_diff,vertex,vertex,coord_pt,coord_pt,radial_next]
  ring

theorem chord_step (i : Fin n) :
    chord c a (ProblemStatement.next i) = step n * chord c a i := by
  rw [chord_eq,chord_eq,radial_next]
  ring

theorem chord_norm_eq (i : Fin n) : ‖chord c a i‖ = sideLength a n := by
  rw [chord_eq,norm_mul,radial_norm,sideLength]

theorem back (i : Fin n) :
    vector (vertex c a n (ProblemStatement.next i)) (vertex c a n i) = -chord c a i := by
  rw [chord,vector_diff,vector_diff,neg_sub]

variable {a}

theorem chord_ne (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) : chord c a i ≠ 0 := by
  rw [← norm_pos_iff,chord_norm_eq]
  exact side_pos ha h

theorem turn_next (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    turn (chord c a (ProblemStatement.next i)) (-chord c a i) =
      π - 2 / (n:ℝ) * π := by
  rw [chord_step]
  exact gap h (chord_ne c ha h i)

theorem turn_prev (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    turn (-chord c a i) (chord c a (ProblemStatement.next i)) =
      π + 2 / (n:ℝ) * π := by
  have e := turn_next c ha h i
  have ne : (chord c a (ProblemStatement.next i)).arg ≠ (-chord c a i).arg :=
    mt (turn_zero_iff _ _).mpr (by rw [e]; linarith [(step_range h).2])
  linarith [CellAngleAccounting.turn_complement _ _ ne]

theorem det_ne (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    let u := chord c a (ProblemStatement.next i)
    let v := -chord c a i
    u.re * v.im - u.im * v.re ≠ 0 := by
  dsimp only
  rw [← turn_det,turn_next c ha h,Real.sin_pi_sub]
  exact mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr (chord_ne c ha h _))
    (norm_ne_zero_iff.mpr (neg_ne_zero.mpr (chord_ne c ha h _))))
    (Real.sin_pos_of_pos_of_lt_pi (step_range h).1 (step_range h).2).ne'

theorem side (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    segment ℝ (vertex c a n i) (vertex c a n (ProblemStatement.next i)) ⊆
      frontier (polygon c a n) := by
  rw [frontier_eq c ha h]
  exact Set.subset_iUnion (edge (vertex c a n)) i

theorem corner_next (ha : a ≠ 0) (h : 3 ≤ n) (j : Fin n) :
    trueCorner (polygon c a n) (vertex c a n (ProblemStatement.next j)) := by
  let p := vertex c a n (ProblemStatement.next j)
  let q := vertex c a n (ProblemStatement.next (ProblemStatement.next j))
  let r := vertex c a n j
  have left : LocalPolygonGeometry.edgeSet p q ⊆ frontier (polygon c a n) := by
    rw [SimplePolygonLocal.edgeSet_eq_segment]
    exact side c ha h _
  have right : LocalPolygonGeometry.edgeSet p r ⊆ frontier (polygon c a n) := by
    rw [SimplePolygonLocal.edgeSet_eq_segment,segment_symm]
    exact side c ha h j
  refine ⟨side c ha h j (right_mem_segment ..),?_⟩
  rintro ⟨U,hU,hpU,d,e,_,⟨t,_,_,hp⟩,hlocal⟩
  rw [LeafRawBridge.mix_eq_edgePoint] at hp
  obtain ⟨k,hx,hy⟩ := LeafStraightRuns.ray_on_local_line _ p q d e U hU hpU t hp hlocal left
  obtain ⟨l,hr,hs⟩ := LeafStraightRuns.ray_on_local_line _ p r d e U hU hpU t hp hlocal right
  apply det_ne c ha h j
  rw [← back]
  change (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1) = 0
  rw [hx,hy,hr,hs]
  ring

theorem corner (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    trueCorner (polygon c a n) (vertex c a n i) := by
  obtain ⟨j,e⟩ := (finRotate n).surjective i
  rw [SimplePolygonLocal.rotate_eq_next] at e
  rw [← e]
  exact corner_next c ha h j

theorem listed (ha : a ≠ 0) (h : 3 ≤ n) {p : Plane} (hp : trueCorner (polygon c a n) p) :
    ∃ i, vertex c a n i = p :=
  LeafRawBridge.trueCorner_is_raw_vertex _ _ h (vertex_injective ha c n) (frontier_eq c ha h)
    (fun _ _ ne _ hx => ⟨common_endpoint ha h ne hx.1 hx.2,
      common_endpoint ha h ne.symm hx.2 hx.1⟩) p hp

def cornerEquiv (ha : a ≠ 0) (h : 3 ≤ n) :
    Fin n ≃ {p // trueCorner (polygon c a n) p} :=
  Equiv.ofBijective (fun i => ⟨_,corner c ha h i⟩)
    ⟨fun _ _ e => vertex_injective ha c n (congrArg Subtype.val e),by
      rintro ⟨p,hp⟩
      obtain ⟨i,rfl⟩ := listed c ha h hp
      exact ⟨i,rfl⟩⟩

theorem count (ha : a ≠ 0) (h : 3 ≤ n) :
    Nat.card {p // trueCorner (polygon c a n) p} = n := by
  rw [← Nat.card_congr (cornerEquiv c ha h),Nat.card_eq_fintype_card,Fintype.card_fin]

end
end PolygonDissection.Research.RowGraph.RegularHull
