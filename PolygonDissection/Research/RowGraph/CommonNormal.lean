import PolygonDissection.Research.RowGraph.VisualAngle
import PolygonDissection.Research.RowGraph.Motion

/-! # Moving a boundary a little to the left in a common coordinate frame -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement CellOrientation GeometricSubdivision LocalPolygonGeometry Aligned
open Set Filter
open scoped Classical Topology ComplexConjugate
noncomputable section

/-- Vertical translation for the horizontal functional `x ↦ (z * coord x).re`. -/
def shift (z : ℂ) (t : ℝ) (x : Plane) : Plane := x + t • (z.im,z.re)

theorem shift_near (z : ℂ) {x : Plane} {U : Set Plane} (o : IsOpen U) (m : x ∈ U) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift z t x ∈ U := by
  have c : Continuous (fun t => shift z t x) := by unfold shift; fun_prop
  exact (c.continuousWithinAt (s := Ioi 0)).eventually (o.eventually_mem (by simpa [shift] using m))

theorem offset (z : ℂ) (t : ℝ) (a b x : Plane) :
    signedLine a b (shift z t x) =
      signedLine a b x + t * (z * (coord b - coord a)).re := by
  simp [shift,signedLine,AffineSectorTransport.det,coord]
  ring

variable {P Q : Set Plane} {a b x : Plane} {l : Bool}

theorem on_line (h : x ∈ edgeSet a b) : signedLine a b x = 0 := by
  obtain ⟨t,_,rfl⟩ := h
  dsimp [signedLine,AffineSectorTransport.det,edgePoint]
  ring

theorem shifted_side (s : SideAt P a b x l) (line : signedLine a b x = 0)
    {z : ℂ} (h : 0 < (z * (coord b - coord a)).re) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift z t x ∈ interior P ↔ l = true := by
  obtain ⟨U,o,m,r⟩ := s
  filter_upwards [shift_near z o m,self_mem_nhdsWithin] with t ht (p : 0 < t)
  rw [r _ ht,offset,line,zero_add]
  split
  · exact iff_of_true (mul_pos p h) ‹_›
  · exact iff_of_false (not_lt.mpr (mul_pos p h).le) ‹_›

/-- Every sufficiently short displacement to the left of u lies inside. -/
def LeftGerm (P : Set Plane) (x : Plane) (u : ℂ) : Prop :=
  ∀ z : ℂ, 0 < (z*u).re → ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift z t x ∈ interior P

theorem germ (s : SideAt P a b x l) (line : signedLine a b x = 0) (ne : a ≠ b) :
    ∃ u : ℂ, u ≠ 0 ∧ LeftGerm P x u := by
  cases l
  · refine ⟨_,sub_ne_zero.mpr (coord_injective.ne ne),fun _ h => ?_⟩
    have e := shifted_side (sideAt_reverse _ _ _ _ _ s) (by rw [signedLine_reverse,line,neg_zero]) h
    exact e.mono fun _ hx => hx.mpr rfl
  refine ⟨_,sub_ne_zero.mpr (coord_injective.ne ne.symm),fun _ h => ?_⟩
  exact (shifted_side s line h).mono fun _ hx => hx.mpr rfl

variable {u v z : ℂ}

/-- Two incident open half-planes must point in opposite directions
if they belong to distinct chambers. -/
theorem LeftGerm.opposed (p : LeftGerm P x u) (q : LeftGerm Q x v)
    (d : Disjoint (interior P) (interior Q)) : (0:ℂ) ∈ segment ℝ u v := by
  by_contra e
  obtain ⟨z,h,k⟩ := common_frame e
  obtain ⟨_,i,j⟩ := ((p z h).and (q z k)).exists
  exact disjoint_left.mp d i j

theorem negative_other (h : (0:ℂ) ∈ segment ℝ u v)
    (m : v ≠ 0) (p : 0 < (z*u).re) : 0 < (-z*v).re := by
  obtain ⟨s,t,b,c,e,add⟩ := h
  have S : 0 < s := b.lt_of_ne (by
    intro q
    rw [← q] at e add
    exact m (by simpa [show t = 1 by linarith] using add))
  have a := congrArg (fun r : ℂ => (z*r).re) add
  simp only [mul_add,mul_smul_comm,Complex.add_re,Complex.smul_re,smul_eq_mul,mul_zero,Complex.zero_re] at a
  rw [neg_mul,Complex.neg_re,neg_pos]
  exact neg_of_mul_neg_right (show t*(z*v).re < 0 by linarith [mul_pos S p]) c

/-- Three pairwise disjoint interiors cannot all be locally
half-planes at one point. No chart common to all owners is needed. -/
theorem no_three {R : Set Plane} {w : ℂ}
    (p : LeftGerm P x u) (q : LeftGerm Q x v) (r : LeftGerm R x w)
    (a : u ≠ 0) (b : v ≠ 0) (c : w ≠ 0)
    (d : Disjoint (interior P) (interior Q))
    (e : Disjoint (interior P) (interior R))
    (f : Disjoint (interior Q) (interior R)) : False := by
  have y : 0 < (conj u * u).re := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr a
  obtain ⟨_,i,j⟩ := ((q _ (negative_other (p.opposed q d) b y)).and
    (r _ (negative_other (p.opposed r e) c y))).exists
  exact disjoint_left.mp f i j

end
end PolygonDissection.Research.RowGraph.Secant
