import PolygonDissection.Research.RowGraph.Motion
import PolygonDissection.Research.RowGraph.Straight

/-! # A Euclidean coordinate on each actual straight circuit

The coordinate increases against the orientation of a chosen true
edge. We will choose the exterior edge on every exterior circuit.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

/-- Oriented arclength axis. -/
structure Axis where
  origin : Plane
  dir : ℂ
  unit : ‖dir‖ = 1

namespace Axis
variable (L : Axis) {a b c : Plane}

theorem ne : L.dir ≠ 0 := norm_pos_iff.mp (by rw [L.unit]; exact zero_lt_one)

def atPoint (p : Plane) := (vector L.origin p / L.dir).re
def On (p : Plane) : Prop := vector L.origin p = (L.atPoint p : ℂ) * L.dir

theorem coordinate {p : Plane} {t : ℝ} (e : vector L.origin p = (t : ℂ) * L.dir) :
    L.atPoint p = t := by
  rw [atPoint,e,mul_div_cancel_right₀ _ L.ne,Complex.ofReal_re]

theorem on_of {p : Plane} {t : ℝ} (e : vector L.origin p = (t : ℂ) * L.dir) : L.On p := by
  rw [On,L.coordinate e]; exact e

theorem difference (ha : L.On a) (hb : L.On b) :
    vector a b = ((L.atPoint b - L.atPoint a : ℝ) : ℂ) * L.dir := by
  rw [Complex.ofReal_sub,sub_mul,← show vector L.origin a = _ from ha,
    ← show vector L.origin b = _ from hb]
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm,vector_add]))

theorem extend (ha : L.On a) {t : ℝ} (e : vector a b = (t : ℂ) * L.dir) :
    L.On b ∧ L.atPoint b = L.atPoint a + t := by
  have he : vector L.origin b = ((L.atPoint a + t : ℝ) : ℂ) * L.dir := by
    rw [← vector_add L.origin a b,e,Complex.ofReal_add,add_mul,← show vector L.origin a = _ from ha]
  exact ⟨L.on_of he,L.coordinate he⟩

theorem inj (ha : L.On a) (hb : L.On b) (eq : L.atPoint a = L.atPoint b) : a = b := by
  apply vector_inj L.origin
  exact (show vector L.origin a = _ from ha).trans (eq.symm ▸ (show vector L.origin b = _ from hb).symm)

theorem length (ha : L.On a) (hb : L.On b) :
    |L.atPoint b - L.atPoint a| = Real.sqrt (sqDist a b) := by
  rw [← vector_norm,L.difference ha hb,norm_mul,L.unit,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem point_on (ha : L.On a) (hb : L.On b) (u : ℝ) :
    L.On (edgePoint a b u) ∧ L.atPoint (edgePoint a b u) =
      L.atPoint a + u * (L.atPoint b - L.atPoint a) := by
  apply L.extend ha
  rw [vector_edgePoint,L.difference ha hb,Complex.ofReal_mul,mul_assoc]

theorem between (ha : L.On a) (hb : L.On b) {t : ℝ}
    (ht : L.atPoint a < t ∧ t < L.atPoint b ∨ L.atPoint b < t ∧ t < L.atPoint a) :
    ∃ u : ℝ, (0 < u ∧ u < 1) ∧ L.atPoint (edgePoint a b u) = t := by
  refine ⟨(t-L.atPoint a)/(L.atPoint b-L.atPoint a),?_,?_⟩
  · rcases ht with ⟨lo,hi⟩|⟨lo,hi⟩
    · have h := sub_pos.mpr (lo.trans hi)
      exact ⟨div_pos (sub_pos.mpr lo) h,(div_lt_one h).mpr (by linarith)⟩
    have h := sub_neg.mpr (lo.trans hi)
    exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hi) h,(div_lt_one_of_neg h).mpr (by linarith)⟩
  · have ne : L.atPoint b - L.atPoint a ≠ 0 := by rcases ht with h|h <;> linarith
    rw [(L.point_on ha hb _).2,div_mul_cancel₀ _ ne,add_sub_cancel]

/-- Orientation in an arclength coordinate fixes the directed ray. -/
theorem bearing (ha : L.On a) (hb : L.On b) (ne : a ≠ b) :
    (vector a b).arg = (if L.atPoint a < L.atPoint b then L.dir else -L.dir).arg := by
  rw [L.difference ha hb]
  split
  · exact Complex.arg_real_mul _ (sub_pos.mpr ‹_›)
  have lt := lt_of_le_of_ne (le_of_not_gt ‹_›) (fun eq => ne (L.inj ha hb eq.symm))
  simpa only [Complex.ofReal_neg,neg_mul,mul_neg,neg_neg] using
    Complex.arg_real_mul (-L.dir) (neg_pos.mpr (sub_neg.mpr lt))

theorem on_segment (ha : L.On a) (hb : L.On b) (hc : L.On c)
    (lo : L.atPoint a ≤ L.atPoint c) (hi : L.atPoint c ≤ L.atPoint b) :
    c ∈ segment ℝ a b := by
  rcases lo.eq_or_lt with e|lo
  · rw [← L.inj ha hc e]; exact left_mem_segment ..
  rcases hi.eq_or_lt with e|hi
  · rw [L.inj hc hb e]; exact right_mem_segment ..
  obtain ⟨t,⟨p,q⟩,e⟩ := L.between ha hb (.inl ⟨lo,hi⟩)
  rw [← SimplePolygonLocal.edgeSet_eq_segment]
  exact ⟨t,⟨p.le,q.le⟩,L.inj (L.point_on ha hb _).1 hc e⟩

end Axis

variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
local notation "σ" => follow w h

def backwards (x : X) : Axis where
  origin := w.edges.q x
  dir := -chord w x / (‖chord w x‖ : ℂ)
  unit := by
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr (chord_ne w x))]

def OnEdge (L : Axis) (x : X) : Prop := L.On (w.edges.p x) ∧ L.On (w.edges.q x)

theorem backwards_spec (x : X) :
    OnEdge w (backwards w x) x ∧ (backwards w x).atPoint (w.edges.q x) <
      (backwards w x).atPoint (w.edges.p x) := by
  let L := backwards w x
  have start : L.On (w.edges.q x) := by
    apply L.on_of (t := 0)
    apply Complex.ext <;> simp [L,backwards,vector]
  have eq : vector (w.edges.q x) (w.edges.p x) = (‖chord w x‖ : ℂ) * L.dir := by
    have ne : (‖chord w x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (chord_ne w x)
    rw [vector_reverse]
    change -chord w x = _ * (-chord w x / (‖chord w x‖ : ℂ))
    rw [mul_comm, div_mul_cancel₀ _ ne]
  obtain ⟨fin,e⟩ := L.extend start eq
  refine ⟨⟨fin,start⟩,?_⟩
  change L.atPoint _ < L.atPoint _
  rw [e]
  exact lt_add_of_pos_right _ (norm_pos_iff.mpr (chord_ne w x))

theorem on_cycle (L : Axis) {x y : X} (hx : OnEdge w L x)
    (same : (σ).SameCycle x y) : OnEdge w L y := by
  apply along_cycle same hx
  intro i _ hi
  have hy : L.On (w.edges.p (σ i)) := by rw [follow_point]; exact hi.2
  obtain ⟨r,_,eq,_⟩ := follow_ratio w h i
  refine ⟨hy,(L.extend hy (t := r*(L.atPoint (w.edges.q i)-L.atPoint (w.edges.p i))) ?_).1⟩
  change chord w (σ i) = _
  rw [eq,chord,L.difference hi.1 hi.2,Complex.ofReal_mul,mul_assoc]

include h in
/-- When two directed intervals on the same line agree in direction,
overlap in their interiors forces the true edges to be identical. -/
theorem aligned_unique (L : Axis) (x y : X) (hx : OnEdge w L x) (hy : OnEdge w L y)
    (up : L.atPoint (w.edges.p x) < L.atPoint (w.edges.q x) ↔
          L.atPoint (w.edges.p y) < L.atPoint (w.edges.q y))
    {t : ℝ}
    (tx : L.atPoint (w.edges.p x) < t ∧ t < L.atPoint (w.edges.q x) ∨
          L.atPoint (w.edges.q x) < t ∧ t < L.atPoint (w.edges.p x))
    (ty : L.atPoint (w.edges.p y) < t ∧ t < L.atPoint (w.edges.q y) ∨
          L.atPoint (w.edges.q y) < t ∧ t < L.atPoint (w.edges.p y)) : x = y := by
  have dir : (chord w x).arg = (chord w y).arg := by
    rw [chord,chord,L.bearing hx.1 hx.2 (w.edges.edge x).1,
      L.bearing hy.1 hy.2 (w.edges.edge y).1]
    simp only [up]
  have late (i j : X) (a : OnEdge w L i) (b : OnEdge w L j)
      (d : (chord w i).arg = (chord w j).arg)
      (half : L.atPoint (w.edges.p i) ≤ L.atPoint (w.edges.p j) ∧
          L.atPoint (w.edges.p j) < L.atPoint (w.edges.q i) ∨
          L.atPoint (w.edges.q i) < L.atPoint (w.edges.p j) ∧
          L.atPoint (w.edges.p j) ≤ L.atPoint (w.edges.p i)) : i = j := by
    apply departure w h d
    · rw [SimplePolygonLocal.edgeSet_eq_segment]
      rcases half with e|e
      · exact L.on_segment a.1 a.2 b.1 e.1 e.2.le
      rw [segment_symm]
      exact L.on_segment a.2 a.1 b.1 e.1.le e.2
    intro e
    rw [e] at half
    simp at half
  rcases tx with ⟨a,b⟩|⟨a,b⟩ <;> rcases ty with ⟨c,d⟩|⟨c,d⟩
  · rcases le_total (L.atPoint (w.edges.p x)) (L.atPoint (w.edges.p y)) with l|l
    · exact late _ _ hx hy dir (.inl ⟨l,c.trans b⟩)
    exact (late _ _ hy hx dir.symm (.inl ⟨l,a.trans d⟩)).symm
  · exact ((c.trans d).asymm (up.mp (a.trans b))).elim
  · exact ((a.trans b).asymm (up.mpr (c.trans d))).elim
  rcases le_total (L.atPoint (w.edges.p x)) (L.atPoint (w.edges.p y)) with l|l
  · exact (late _ _ hy hx dir.symm (.inr ⟨c.trans b,l⟩)).symm
  exact late _ _ hx hy dir (.inr ⟨a.trans d,l⟩)

/-- One common arclength chart per orbit, with a descending
exterior occurrence whenever there is one. -/
structure Charts where
  line : X → Axis
  same : ∀ i j, (σ).SameCycle i j → line i = line j
  along : ∀ i, OnEdge w (line i) i
  outer : ∀ i, w.edges.owner i = none → ∃ j, (σ).SameCycle i j ∧
    w.edges.owner j = none ∧ (line j).atPoint (w.edges.q j) < (line j).atPoint (w.edges.p j)

theorem charts_exist : Nonempty (Charts w h) := by
  let R := Equiv.Perm.SameCycle.setoid (σ)
  let π : X → Quotient R := Quotient.mk R
  have eq (i j : X) : π i = π j ↔ (σ).SameCycle i j :=
    ⟨Quotient.exact,@Quotient.sound _ R i j⟩
  have choose (r : Quotient R) : ∃ j, π j = r ∧
      ((∃ i, π i = r ∧ w.edges.owner i = none) → w.edges.owner j = none) := by
    by_cases e : ∃ i, π i = r ∧ w.edges.owner i = none
    · obtain ⟨i,hi,ext⟩ := e
      exact ⟨i,hi,fun _ => ext⟩
    exact ⟨r.out,Quotient.out_eq _,fun h => (e h).elim⟩
  choose j hj ext using choose
  refine ⟨⟨fun i => backwards w (j (π i)),?_,?_,?_⟩⟩
  · intro i k e
    dsimp only
    rw [(eq _ _).mpr e]
  · intro i
    exact on_cycle w h _ (backwards_spec w _).1 ((eq _ _).mp (hj (π i)))
  intro i hi
  refine ⟨j (π i),(eq _ _).mp (hj (π i)).symm,ext _ ⟨i,rfl,hi⟩,?_⟩
  dsimp only
  rw [hj]
  exact (backwards_spec w _).2

namespace Charts
variable {w h} (A : Charts w h)

def pos (i : X) := (A.line i).atPoint (w.edges.p i)

theorem finish (i : X) : A.pos (σ i) = (A.line i).atPoint (w.edges.q i) := by
  rw [pos,follow_point,← A.same i (σ i) (Equiv.Perm.sameCycle_apply_right.mpr .rfl)]

theorem size (i : X) : |A.pos (σ i)-A.pos i| = Real.sqrt (sqDist (w.edges.p i) (w.edges.q i)) := by
  rw [A.finish]
  exact (A.line i).length (A.along i).1 (A.along i).2

theorem step_v (i : X) :
    chord w i = ((A.pos (σ i) - A.pos i : ℝ) : ℂ) * (A.line i).dir := by
  rw [A.finish]
  exact (A.line i).difference (A.along i).1 (A.along i).2

theorem steps_ne (i : X) : A.pos i ≠ A.pos (σ i) := by
  rw [A.finish]
  exact fun e => (w.edges.edge i).1 ((A.line i).inj (A.along i).1 (A.along i).2 e)

theorem banks : Banks (σ) A.pos := by
  have both (i j : X) (eq : (σ).SameCycle i j)
      (sign : A.pos i < A.pos (σ i) ↔ A.pos j < A.pos (σ j))
      {t : ℝ} (hi : A.pos i < t ∧ t < A.pos (σ i) ∨ A.pos (σ i) < t ∧ t < A.pos i)
      (hj : A.pos j < t ∧ t < A.pos (σ j) ∨ A.pos (σ j) < t ∧ t < A.pos j) : i = j := by
    have onj := A.along j
    simp only [A.finish] at sign hi hj
    simp only [pos,← A.same _ _ eq] at sign hi hj onj
    exact aligned_unique w h _ _ _ (A.along i) onj sign hi hj
  refine ⟨A.steps_ne,?_,?_⟩
  · intro i j same hi hj ij ji
    obtain ⟨t,lo,up⟩ := exists_between (show max (A.pos i) (A.pos j) <
      min (A.pos (σ i)) (A.pos (σ j)) from max_lt (lt_min hi ij) (lt_min ji hj))
    exact both _ _ same (iff_of_true hi hj) (.inl ⟨(max_lt_iff.mp lo).1,(lt_min_iff.mp up).1⟩)
      (.inl ⟨(max_lt_iff.mp lo).2,(lt_min_iff.mp up).2⟩)
  intro i j same hi hj ij ji
  obtain ⟨t,lo,up⟩ := exists_between (show max (A.pos (σ i)) (A.pos (σ j)) <
    min (A.pos i) (A.pos j) from max_lt (lt_min hi ij) (lt_min ji hj))
  exact both _ _ same (iff_of_false (not_lt.mpr hi.le) (not_lt.mpr hj.le))
    (.inr ⟨(max_lt_iff.mp lo).1,(lt_min_iff.mp up).1⟩)
    (.inr ⟨(max_lt_iff.mp lo).2,(lt_min_iff.mp up).2⟩)

theorem fold_iff (i : X) : Fold w h i ↔ Up (σ) A.pos i ≠ Up (σ) A.pos (σ i) := by
  obtain ⟨r,rne,e,iff⟩ := follow_ratio w h i
  have d := A.steps_ne i
  rw [A.step_v,A.step_v,← A.same i (σ i) (Equiv.Perm.sameCycle_apply_right.mpr .rfl),
    ← mul_assoc,← Complex.ofReal_mul] at e
  have scale := Complex.ofReal_injective (mul_right_cancel₀ (A.line i).ne e)
  rw [← iff]
  unfold Up
  rw [← sub_pos (b := A.pos i),← sub_pos (b := A.pos (σ i)),scale,ne_eq,eq_iff_iff]
  have ne := sub_ne_zero.mpr d.symm
  rcases lt_or_gt_of_ne rne with a|a <;> rcases lt_or_gt_of_ne ne with b|b <;>
    simp [mul_pos_iff,a,b,not_lt.mpr a.le,not_lt.mpr b.le]

theorem order (x : X) :
    ∃ i j, (σ).SameCycle x i ∧ (σ).SameCycle x j ∧ i ≠ j ∧
      Peak (σ) A.pos i ∧ Peak (σ) (-A.pos) j ∧
      ∀ k, (σ).SameCycle x k → (Fold w h k ↔ k = i ∨ k = j) := by
  obtain ⟨i,j,hi,hj,ne,u,v,turn⟩ := A.banks.turns x
  exact ⟨i,j,hi,hj,ne,u,v,fun k hk => (A.fold_iff k).trans (turn k hk)⟩

end Charts

end
end PolygonDissection.Research.RowGraph
