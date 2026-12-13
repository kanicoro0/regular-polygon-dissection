import PolygonDissection.LeafProjectedTargetStops
import PolygonDissection.LeafTruePermutation

/-! Exterior triangle nonzero area uses the three corner points and
nonreturn of each actual true run. No clockwise reindexing is needed. -/
namespace PolygonDissection.LeafProjectedArea

open Set ProblemStatement CommonEdgeOwners TargetCornerOwnership LeafRawPlacement LeafRawTargetProfile
open CellOwnerWitness CellKernelCount LeafCornerOccurrences LeafTrueRuns LeafTruePermutation
open OrientedArea
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A] {P : A → Set Plane}
variable (t : Raw (withExterior (triangle unitAreaSide) P))

abbrev Exterior := {d : Corner t.data // d.val.1 = none}

def exteriorDart (i : Fin 3) : Exterior t :=
  let hm := (mem_triangleCorners _).mpr ⟨i,rfl⟩
  let e := (triangle_corner_raw t _ hm).2
  let d := e.choose
  ⟨⟨d,(triangle_stop_iff t d e.choose_spec.2).mpr (e.choose_spec.1.symm ▸ hm)⟩,
    e.choose_spec.2⟩

theorem exteriorDart_start (i : Fin 3) :
    t.data.start (exteriorDart t i).val.val = corner unitAreaSide i :=
  ((triangle_corner_raw t _ ((mem_triangleCorners _).mpr ⟨i,rfl⟩)).2).choose_spec.1

def exteriorNumbering : Fin 3 ≃ Exterior t := Equiv.ofBijective (exteriorDart t) ⟨by
  intro i j h
  apply triangle_corner_injective
  rw [← exteriorDart_start t i,h,exteriorDart_start]
, by
  intro d
  obtain ⟨i,hi⟩ := (mem_triangleCorners _).mp
    ((triangle_stop_iff t d.val.val d.property).mp d.val.property)
  refine ⟨i,Subtype.ext (Subtype.ext ?_)⟩
  exact same_start_owner t.data _ _ ((exteriorDart_start t i).trans hi.symm)
    ((exteriorDart t i).property.trans d.property.symm)⟩

def exteriorNext (d : Exterior t) : Exterior t :=
  ⟨nextTrue t.data d.val,(nextTrue_owner t.data d.val).trans d.property⟩

def exteriorPerm : Equiv.Perm (Exterior t) :=
  let inj : Function.Injective (exteriorNext t) := fun _ _ h =>
    Subtype.ext (nextTrue_injective t.data (congrArg Subtype.val h))
  Equiv.ofBijective (exteriorNext t) ⟨inj, Finite.surjective_of_injective inj⟩

theorem exteriorNext_ne (d : Exterior t) : exteriorNext t d ≠ d := by
  intro he
  have hp := congrArg (fun e : Exterior t => t.data.start e.val.val) he
  change t.data.start (nextTrue t.data d.val).val = t.data.start d.val.val at hp
  rw [nextTrue_point] at hp
  exact LeafTrueRunSegments.trueRun_nonreturn t.data t.vertices t.size t.distinct t.boundary
    t.intersections t.exactParams t.vertex_mem (trueRun_spec t.data d.val).1 hp.symm

theorem triangle_exterior_sum_ne_zero {F : Type*} [Field F] [Fintype (Exterior t)]
    (proj : Plane → Point F) (hzero : proj (corner unitAreaSide 0) = (0,0))
    (hdet : wedge (proj (corner unitAreaSide 1)) (proj (corner unitAreaSide 2)) ≠ 0) :
    (∑ d : Exterior t, wedge (proj (t.data.start d.val.val))
      (proj (t.data.start (nextTrue t.data d.val).val))) ≠ 0 := by
  let e := exteriorNumbering t
  let g := exteriorPerm t
  let perm := e.trans (g.trans e.symm)
  have hmap (i : Fin 3) : e (perm i) = exteriorNext t (e i) := by
    change e (e.symm (g (e i))) = g (e i)
    rw [Equiv.apply_symm_apply]
  have hfix (i : Fin 3) : perm i ≠ i := by
    intro hi
    exact exteriorNext_ne t _ ((hmap i).symm.trans (congrArg e hi))
  have hp (i : Fin 3) : t.data.start (e i).val.val = corner unitAreaSide i :=
    exteriorDart_start t i
  have hn (i : Fin 3) :
      t.data.start (nextTrue t.data (e i).val).val = corner unitAreaSide (perm i) :=
    (congrArg (fun d : Exterior t => t.data.start d.val.val) (hmap i).symm).trans (hp (perm i))
  rw [← Equiv.sum_comp e
    (fun d : Exterior t => wedge (proj (t.data.start d.val.val))
      (proj (t.data.start (nextTrue t.data d.val).val)))]
  simpa only [hp,hn] using three_stop_sum_ne_zero perm hfix
    (fun i => proj (corner unitAreaSide i)) hzero hdet

/-- The scalar descent that sends the side length to one supplies
the determinant premise from the smaller field's square root of 3. -/
theorem triangle_projected_exterior_ne_zero [Fintype (Exterior t)]
    (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K) (u : K) (hu : (u : ℝ) = Real.sqrt 3)
    (hside : ℓ unitAreaSide = 1) :
    (∑ d : Exterior t, wedge (project K ℓ (t.data.start d.val.val))
      (project K ℓ (t.data.start (nextTrue t.data d.val).val))) ≠ 0 := by
  apply triangle_exterior_sum_ne_zero t (project K ℓ)
  · simp [project,corner]
  have hc (x : K) : ℓ ((x : ℝ) * unitAreaSide) = x := by
    change ℓ (x • unitAreaSide) = x
    rw [map_smul, hside, smul_eq_mul, mul_one]
  have htwo : ((2 : K) : ℝ) = 2 := map_natCast K.subtype 2
  have hy : Real.sqrt 3 * unitAreaSide / 2 = ((u/2 : K) : ℝ) * unitAreaSide := by
    rw [Subfield.coe_div, htwo, hu]
    ring
  have hproj : ℓ (Real.sqrt 3 * unitAreaSide / 2) = u/2 := by rw [hy,hc]
  have hu0 : u ≠ 0 := by
    intro h
    have hf : (u : ℝ) = 0 := by simp [h]
    rw [hu] at hf
    exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne' hf
  have hdet : u/2 ≠ 0 := div_ne_zero hu0 (by norm_num)
  simpa [project,wedge,corner,hside,hproj] using hdet

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.triangle_exterior_sum_ne_zero
#print axioms PolygonDissection.LeafProjectedArea.triangle_projected_exterior_ne_zero
