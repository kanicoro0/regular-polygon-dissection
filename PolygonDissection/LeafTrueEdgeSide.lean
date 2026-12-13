import PolygonDissection.LeafRawPlacement
import PolygonDissection.LeafRigidOrientation

/-! Read the determinant sign on the same genuine edge even when the
two raw subdivisions of that edge have different first and last cells. -/
namespace PolygonDissection.LeafTrueEdgeSide

open Set ProblemStatement ProblemNormalization LeafRawPlacement LeafRigidOrientation
open LeafCornerOccurrences LeafTrueRuns CellOrientation GeometricSubdivision
open LeafActualCongruence
noncomputable section

def Germ (P : Set Plane) (a b : Plane) (left : Bool) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    SideAt P a b (edgePoint a b t) left

private theorem germ_of_chord {P : Set Plane} {a b c : Plane} {l : Bool}
    {k : ℝ} (hk : 0 < k)
    (hx : c.1-a.1 = k*(b.1-a.1)) (hy : c.2-a.2 = k*(b.2-a.2))
    (h : ∀ t : ℝ, 0 < t → t < 1 → SideAt P a b (edgePoint a b t) l) :
    Germ P a c l := by
  refine ⟨k⁻¹,inv_pos.mpr hk,fun t ht hu => ?_⟩
  have htk : t*k < 1 := (lt_div_iff₀ hk).mp (by simpa only [one_div] using hu)
  have he : edgePoint a c t = edgePoint a b (t*k) := by
    apply Prod.ext <;> dsimp [edgePoint] <;> first | rw [hx]; ring | rw [hy]; ring
  rw [he]
  exact sideAt_scale P a b c _ k hk hx hy l (h _ (mul_pos ht hk) htk)

private theorem image_side {P U : Set Plane} (f : RigidMotion)
    (hf : f.toEquiv '' P = U) {a b : Plane} (hn : a ≠ b) {l : Bool}
    (hs : Germ P a b true) (ht : Germ U (f.toEquiv a) (f.toEquiv b) l) :
    decide (orientation f = 1) = l := by
  obtain ⟨r,hr,gs⟩ := hs
  obtain ⟨s,hs,gt⟩ := ht
  let t := min r s / 2
  have ht0 := half_pos (lt_min hr hs)
  have hl : t < r := lt_of_lt_of_le (half_lt_self (lt_min hr hs)) (min_le_left _ _)
  have hm : t < s := lt_of_lt_of_le (half_lt_self (lt_min hr hs)) (min_le_right _ _)
  have hh := sideAt_image f P a b (edgePoint a b t) (gs t ht0 hl)
  rw [hf,← LeafRawBridge.mix_eq_edgePoint,rigid_preserves_mix,LeafRawBridge.mix_eq_edgePoint] at hh
  exact sideAt_unique _ _ _ t (fun h => hn (f.toEquiv.injective h)) _ _ hh (gt t ht0 hm)

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)
variable (closed : ∀ i, IsClosed (Q i)) (regular : ∀ i, closure (interior (Q i)) = Q i)

include closed regular in
theorem endpoint_germs (x : Corner w.data) :
    Germ (Q x.val.1) (w.edges.p x) (w.edges.q x) true ∧
    Germ (Q x.val.1) (w.edges.q x) (w.edges.p x) false := by
  let a := x.val
  let l := trueLast w.data x
  have run := (trueRun_spec w.data x).1
  obtain ⟨k,hk,hx,hy,_,_⟩ := LeafTrueRunSegments.trueRun_chord w.data w.vertices
    w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem _ run rfl
  obtain ⟨m,hm,mx,my⟩ := LeafTrueEdgeCoverage.run_last_ratio w.data w.vertices
    w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem _ run rfl
  change Germ (Q a.1) (w.data.start a) (w.data.start (nextTrue w.data x).val) true ∧
    Germ (Q a.1) (w.data.start (nextTrue w.data x).val) (w.data.start a) false
  rw [nextTrue_point]
  constructor
  · apply germ_of_chord (b := w.data.finish a) hk hx hy
    exact CellAngleArc.directed_left_all w.data w.vertices w.size w.distinct w.boundary
      w.intersections w.exactParams closed regular a
  · apply germ_of_chord (b := w.data.start l) hm
    · change (w.data.start a).1 - (w.data.finish l).1 = m * ((w.data.start l).1 - (w.data.finish l).1)
      linarith only [mx]
    · change (w.data.start a).2 - (w.data.finish l).2 = m * ((w.data.start l).2 - (w.data.finish l).2)
      linarith only [my]
    intro t ht ht1
    have h := CellAngleArc.directed_left_all w.data w.vertices w.size w.distinct w.boundary
      w.intersections w.exactParams closed regular l (1-t) (by linarith) (by linarith)
    have hr := sideAt_reverse _ _ _ _ true h
    have he : edgePoint (w.data.start l) (w.data.finish l) (1-t) =
        edgePoint (w.data.finish l) (w.data.start l) t := by
      apply Prod.ext <;> dsimp [edgePoint] <;> ring
    rw [he] at hr
    have ho : a.1 = l.1 := CellKernelIntervals.run_owner w.data _ run
    rw [ho]
    exact hr

variable {U : Option A → Set Plane} (s : Raw U)

include closed regular in
theorem oriented_ends (x : Corner w.data) (y : Corner s.data) (f : RigidMotion)
    (closed' : ∀ i, IsClosed (U i)) (regular' : ∀ i, closure (interior (U i)) = U i)
    (hf : f.toEquiv '' Q x.val.1 = U y.val.1)
    (he : sameEnds (f.toEquiv (w.edges.p x)) (f.toEquiv (w.edges.q x))
      (s.edges.p y) (s.edges.q y)) :
    (s.edges.p y,s.edges.q y) = if orientation f = 1 then
      (f.toEquiv (w.edges.p x),f.toEquiv (w.edges.q x)) else
      (f.toEquiv (w.edges.q x),f.toEquiv (w.edges.p x)) := by
  classical
  have hx := (endpoint_germs w closed regular x).1
  have hy := endpoint_germs s closed' regular' y
  have hn := (w.edges.edge x).1
  rcases he with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · have h := image_side f hf hn hx (hp ▸ hq ▸ hy.1)
    rw [if_pos (of_decide_eq_true h),hp,hq]
  · have h := image_side f hf hn hx (hp ▸ hq ▸ hy.2)
    rw [if_neg (of_decide_eq_false h),hp,hq]

end
end PolygonDissection.LeafTrueEdgeSide

#print axioms PolygonDissection.LeafTrueEdgeSide.oriented_ends
