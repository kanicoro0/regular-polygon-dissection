import PolygonDissection.CellAngleArc
import PolygonDissection.DirectedAngle
import PolygonDissection.CellKernelCount
import PolygonDissection.LocalCyclicOrder

/-! Local angular keys on the original outgoing occurrence fiber.
Only the geometric empty-open-arc obligation is left to the circle
localization argument. Draft pending build. -/
namespace PolygonDissection.CellAngularFiber
open Set AffineSectorTransport GeometricSubdivision
open CellOwnerWitness CellFaceOrder CellOrientation DirectedCells
open CellKernelCount CellAngleArc DirectedAngle
noncomputable section
open scoped BigOperators

/-- Common directed rays have the same local left half-plane.
This uses side germs at arbitrary strict parameters, not an
independent matching of cells or their endpoints. -/
theorem same_ray_left_overlap (P Q : Set Plane) (a b c : Plane)
    (hab : a≠b) (k : ℝ) (hk : 0<k)
    (hx : c.1-a.1=k*(b.1-a.1))
    (hy : c.2-a.2=k*(b.2-a.2))
    (hP : ∀ t : ℝ, 0<t → t<1 →
      SideAt P a b (edgePoint a b t) true)
    (hQ : ∀ t : ℝ, 0<t → t<1 →
      SideAt Q a c (edgePoint a c t) true) :
    ∃ z, z∈interior P ∧ z∈interior Q := by
  let t := min k 1 / 2
  have ht : 0<t := half_pos (lt_min hk zero_lt_one)
  have ht1 : t<1 := by
    have h := min_le_right k (1:ℝ)
    dsimp [t]
    linarith
  have htk : t<k := by
    have h := min_le_left k (1:ℝ)
    dsimp [t]
    linarith
  let w := t/k
  have hw : 0<w := div_pos ht hk
  have hw1 : w<1 := (div_lt_one hk).mpr htk
  have htw : w*k=t := div_mul_cancel₀ t hk.ne'
  have he : edgePoint a c w=edgePoint a b t := by
    apply Prod.ext
    · change a.1+w*(c.1-a.1)=a.1+t*(b.1-a.1)
      rw [hx,← mul_assoc,htw]
    · change a.2+w*(c.2-a.2)=a.2+t*(b.2-a.2)
      rw [hy,← mul_assoc,htw]
  obtain ⟨U,hU,hp,hi⟩ := hP t ht ht1
  obtain ⟨W,hW,hq,hj⟩ := hQ w hw hw1
  rw [he] at hq
  obtain ⟨z,hz,hpos⟩ := positive_sample a b t hab (U∩W)
    (hU.inter hW) ⟨hp,hq⟩
  have hs : signedLine a c z=k*signedLine a b z := by
    unfold signedLine det
    dsimp only
    rw [hx,hy]
    ring
  refine ⟨z,(hi z hz.1).mpr hpos,(hj z hz.2).mpr ?_⟩
  rw [hs]
  exact mul_pos hk hpos

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
  (D : Data n v s Q)

def ray (d : Occurrence n s) : ℂ :=
  ⟨(D.finish d).1-(D.start d).1,(D.finish d).2-(D.start d).2⟩

theorem ray_ne (d : Occurrence n s) : ray D d≠0 := by
  intro h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  have he : D.start d=D.finish d := by
    apply Prod.ext
    · change (D.finish d).1-(D.start d).1=0 at hx
      exact (sub_eq_zero.mp hx).symm
    · change (D.finish d).2-(D.start d).2=0 at hy
      exact (sub_eq_zero.mp hy).symm
  exact D.nondegenerate d.1 d.2 he

/-- Distinct raw outgoing darts cannot have equal angular keys.
The proof is independent of the full two-owner cell decomposition:
same-direction left germs would give intersecting interiors. -/
theorem arg_injective_at_vertex
    (hleft : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (p : Plane) :
    Function.Injective (fun d : {d : Occurrence n s // D.start d=p} =>
      Complex.arg (ray D d.val)) := by
  intro d e he
  have hscale := (Complex.arg_eq_arg_iff (ray_ne D d.val) (ray_ne D e.val)).mp he
  rw [← Complex.ofReal_div] at hscale
  let k : ℝ := ‖ray D e.val‖/‖ray D d.val‖
  have hk : 0<k := div_pos (norm_pos_iff.mpr (ray_ne D e.val))
    (norm_pos_iff.mpr (ray_ne D d.val))
  have hx := congrArg Complex.re hscale
  have hy := congrArg Complex.im hscale
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,zero_add,add_zero] at hx hy
  change k*((D.finish d.val).1-(D.start d.val).1)=
    (D.finish e.val).1-(D.start e.val).1 at hx
  change k*((D.finish d.val).2-(D.start d.val).2)=
    (D.finish e.val).2-(D.start e.val).2 at hy
  rw [d.property,e.property] at hx hy
  have hp : p≠D.finish d.val := by
    exact fun h => D.nondegenerate d.val.1 d.val.2 (d.property.trans h)
  have hl := hleft d.val
  have hr := hleft e.val
  rw [d.property] at hl
  rw [e.property] at hr
  obtain ⟨z,hz,hz'⟩ := same_ray_left_overlap (Q d.val.1) (Q e.val.1)
    p (D.finish d.val) (D.finish e.val) hp k hk hx.symm hy.symm hl hr
  have ho : d.val.1=e.val.1 := by
    by_cases hh : d.val.1=e.val.1
    · exact hh
    · exact (Set.disjoint_left.mp (hdis hh) hz hz').elim
  apply Subtype.ext
  exact same_start_owner D _ _ (d.property.trans e.property.symm) ho

abbrev Fiber (p : Plane) := {d : Occurrence n s // D.start d=p}

def angleKey (p : Plane) (d : Fiber D p) : ℝ := Complex.arg (ray D d.val)

/-- The interior sector of owner d.1 goes from d to rho^-1 d,
because the incoming face edge has been reversed. -/
def ccw (p : Plane) (d : Fiber D p) : Fiber D p :=
  ⟨D.rho.symm d.val,by
    have h := D.rho_start (D.rho.symm d.val)
    rw [D.rho.apply_symm_apply] at h
    exact h.symm.trans d.property⟩

theorem ccw_ne (p : Plane) (d : Fiber D p) : ccw D p d≠d := by
  intro h
  have he := congrArg Subtype.val h
  change D.rho.symm d.val=d.val at he
  have hf := congrArg D.rho he
  rw [D.rho.apply_symm_apply] at hf
  exact D.rho_ne d.val hf.symm

def sectorAngle (p : Plane) (d : Fiber D p) : ℝ :=
  turn (ray D d.val) (ray D (ccw D p d).val)

theorem sectorAngle_eq_gap (p : Plane) (d : Fiber D p) :
    sectorAngle D p d=LocalCyclicOrder.gap (2*Real.pi)
      (angleKey D p) d (ccw D p d) := rfl

/-- The angular sum uses the existing finite-order theorem. Its one
remaining geometric premise is absence of an intermediate ray in the
actual owner's open arc. No classification of rotation systems. -/
theorem local_angle_sum (p : Plane) [Fintype (Fiber D p)] [Nonempty (Fiber D p)]
    (hinj : Function.Injective (angleKey D p))
    (hskip : ∀ d e : Fiber D p, ¬ (0<turn (ray D d.val) (ray D e.val) ∧
      turn (ray D d.val) (ray D e.val)<sectorAngle D p d)) :
    (∑ d : Fiber D p, sectorAngle D p d)=2*Real.pi := by
  have hspan (d e : Fiber D p) : angleKey D p d-angleKey D p e<2*Real.pi := by
    have hd := Complex.arg_mem_Ioc (ray D d.val)
    have he := Complex.arg_mem_Ioc (ray D e.val)
    unfold angleKey
    linarith [hd.2,he.1]
  have hg := LocalCyclicOrder.sum_gaps (2*Real.pi) (angleKey D p) (ccw D p)
    hinj hspan (ccw_ne D p) hskip
  simpa only [sectorAngle_eq_gap] using hg

end
end PolygonDissection.CellAngularFiber
