import PolygonDissection.Research.RowGraph.ConvexHost
import PolygonDissection.Research.EndpointGeometry.TwoShores
import PolygonDissection.LeafRawVertexProfile

/-! # Local angle mass and the omitted sectors

At an actual vertex there is at most one omitted sector. The excess
of this sector over π is the turn at the host corner. A subdivision
point with no retained sector has degree two.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open scoped BigOperators
namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable {p : Plane}
local notation "S" => trueSectors D

/-- At least one of the pieces has a true corner here. -/
def Active (p : Plane) : Prop := (S p).Nonempty

/-- Sum of all real corner angles in units of π. -/
def mass (p : Plane) : ℝ := (∑ e ∈ S p, sectorAngle D p e) / Real.pi

def omitted (p : Plane) := (S p)ᶜ

def Mark (p : Plane) := Active w p ∧ p ∉ corners w ∧ mass w p = 1

theorem sector_mem (d : Fiber D p) :
    d ∈ S p ↔ d.val.1 ≠ none ∧ EndpointGeometry.IsCorner w d.val := by
  rw [mem_trueSectors,EndpointGeometry.IsCorner,d.property]

theorem active_vertex (hp : Active w p) : p ∈ w.vertices := by
  obtain ⟨d,_⟩ := hp
  exact d.property ▸ w.start_mem_vertices d.val

theorem active_piece : Active w p ↔ ∃ i, trueCorner (P i) p := w.sector_present p

theorem active_true {d : O} (hd : d.1 ≠ none) (ht : EndpointGeometry.IsCorner w d) :
    Active w (w.data.start d) :=
  ⟨⟨d,rfl⟩,(sector_mem w _).mpr ⟨hd,ht⟩⟩

theorem active_start (i : Piece w) : Active w (w.edges.p i.val) :=
  active_true w (real_ne w i) i.val.property

theorem active_end (i : Piece w) : Active w (w.edges.q i.val) :=
  active_true w (fun e => real_ne w i ((LeafTrueRuns.nextTrue_owner D i.val).symm.trans e))
    (truePerm D i.val).property

theorem flat (d : Fiber D p) : ¬ EndpointGeometry.IsCorner w d.val ↔
    sectorAngle D p d = Real.pi := by
  rw [← angle_on_fiber]
  exact LeafAngleSupply.flat_iff D w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem d.val

theorem omit_count (p : Plane) :
    (S p).card + (omitted w p).card = Fintype.card (Fiber D p) :=
  Finset.card_add_card_compl _

theorem star_two (d : O) : 2 ≤ Fintype.card (Fiber D (w.data.start d)) := by
  apply Fintype.one_lt_card_iff.mpr
  exact ⟨⟨_,w.data.rho_start d⟩,⟨d,rfl⟩,fun e => w.data.rho_ne _ (congrArg Subtype.val e)⟩

include B

theorem active_corner (hp : p ∈ corners w) : Active w p := by
  obtain ⟨d,hd,ext⟩ := (B.profile w).cover p hp
  let c : X := ⟨d,((B.profile w).stop _ ext).mpr (hd.symm ▸ hp)⟩
  let a := nextSector w (B.rays w) c
  have ra : a.val.1 ≠ none := fun e => next_owner_ne w (B.rays w) c (e.trans ext.symm)
  have ea : w.data.start a.val = p := (next_start w (B.rays w) c).trans hd
  exact ea ▸ active_true w ra a.property

theorem mass_pos (hp : Active w p) : 0 < mass w p :=
  div_pos (Finset.sum_pos (fun d _ => B.positive w p d) hp)
    Real.pi_pos

theorem mass_sum (hp : p ∈ w.vertices) :
    mass w p * Real.pi + ∑ d ∈ omitted w p, sectorAngle D p d = 2 * Real.pi := by
  rw [mass,div_mul_cancel₀ _ Real.pi_ne_zero,omitted,Finset.sum_add_sum_compl]
  letI := w.fiber_nonempty p hp
  exact Secant.angle_sum D w.vertices w.size w.distinct w.boundary w.intersections w.exactParams
    w.vertex_mem B.apart p

theorem omitted_large (d : Fiber D p) (ho : d ∈ omitted w p) : Real.pi ≤ sectorAngle D p d := by
  by_cases he : d.val.1 = none
  · rw [← angle_on_fiber]
    exact B.exterior_angle w d.val he
  exact ((flat w d).mp (fun ht => (Finset.mem_compl.mp ho) ((sector_mem w _).mpr ⟨he,ht⟩))).ge

theorem omitted_bound (hp : p ∈ w.vertices) :
    mass w p + (omitted w p).card ≤ 2 := by
  have bound := Finset.sum_le_sum (s := omitted w p) (fun d hd => B.omitted_large w d hd)
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  apply le_of_mul_le_mul_right _ Real.pi_pos
  rw [add_mul,← B.mass_sum w hp]
  exact add_le_add_left bound _

theorem omitted_unique (hp : Active w p) : (omitted w p).card ≤ 1 := by
  have le := B.omitted_bound w (active_vertex w hp)
  have lt : ((omitted w p).card : ℝ) < 2 := by linarith [B.mass_pos w hp]
  have lt' : (omitted w p).card < 2 := by exact_mod_cast lt
  omega

theorem inactive_degree (hv : p ∈ w.vertices) (empty : ¬ Active w p) :
    Fintype.card (Fiber D p) = 2 := by
  have eq := Finset.not_nonempty_iff_eq_empty.mp empty
  have b := B.omitted_bound w hv
  simp only [mass,omitted,eq,Finset.sum_empty,zero_div,Finset.compl_empty,Finset.card_univ,
    zero_add] at b
  have le : Fintype.card (Fiber D p) ≤ 2 := by exact_mod_cast b
  obtain ⟨d,hd⟩ := (w.fiber_nonempty p hv).some
  exact le.antisymm (hd ▸ star_two w d)

theorem omitted_eq (hp : Active w p) {d : Fiber D p} (hd : d ∈ omitted w p) :
    omitted w p = {d} :=
  Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hd,fun _ he => Finset.card_le_one.mp (B.omitted_unique w hp) _ he _ hd⟩

/-- At a host corner the exterior already uses the only possible
omission. No real face can supply a flat sector there. -/
theorem sharp (hp : p ∈ corners w) : AllTrueAt w p := by
  obtain ⟨x,h,e⟩ := (B.profile w).cover p hp
  have a : EndpointGeometry.IsCorner w x := ((B.profile w).stop x e).mpr (h.symm ▸ hp)
  intro y k
  by_contra no
  have g : (⟨x,h⟩ : Fiber D p) ∈ omitted w p :=
    Finset.mem_compl.mpr fun u => ((sector_mem w _).mp u).1 e
  have t : (⟨y,k⟩ : Fiber D p) ∈ omitted w p :=
    Finset.mem_compl.mpr fun u => no ((sector_mem w _).mp u).2
  rw [B.omitted_eq w (B.active_corner w hp) g,Finset.mem_singleton] at t
  have eq : y = x := congrArg Subtype.val t
  exact no (eq.symm ▸ a)

theorem mass_one_gap (hp : Active w p) {d : Fiber D p} (hd : d ∈ omitted w p) :
    mass w p * Real.pi + sectorAngle D p d = 2 * Real.pi := by
  have eq := B.mass_sum w (active_vertex w hp)
  rwa [B.omitted_eq w hp hd,Finset.sum_singleton] at eq

theorem mass_at_corner (hp : p ∈ corners w) (d : Fiber D p) (hd : d.val.1 = none) :
    mass w p * Real.pi + rawAngle D d.val = 2 * Real.pi ∧ mass w p < 1 := by
  have hm := B.mass_one_gap w (B.active_corner w hp) (d := d)
    (Finset.mem_compl.mpr (fun a => ((sector_mem w _).mp a).1 hd))
  rw [← angle_on_fiber] at hm
  refine ⟨hm,lt_of_mul_lt_mul_right ?_ Real.pi_pos.le⟩
  linarith [B.exterior_reflex w d.val hd (B.sharp w hp _ d.property)]

theorem corner_mass (hp : p ∈ corners w) : 0 < mass w p ∧ mass w p < 1 := by
  obtain ⟨d,hp',hd⟩ := (B.profile w).cover _ hp
  exact ⟨B.mass_pos w (B.active_corner w hp),(B.mass_at_corner w hp ⟨_,hp'⟩ hd).2⟩

theorem mass_off (hp : Active w p) (n : p ∉ corners w) :
    (omitted w p = ∅ ∧ mass w p = 2) ∨
    ∃ d : Fiber D p, omitted w p = {d} ∧ ¬ EndpointGeometry.IsCorner w d.val ∧ mass w p = 1 := by
  rcases (omitted w p).eq_empty_or_nonempty with emp|⟨d,hd⟩
  · have e := B.mass_sum w (active_vertex w hp)
    rw [emp,Finset.sum_empty,add_zero] at e
    exact .inl ⟨emp,mul_right_cancel₀ Real.pi_ne_zero e⟩
  right
  have nf : ¬ EndpointGeometry.IsCorner w d.val := by
    intro tt
    by_cases c : d.val.1 = none
    · exact n (d.property ▸ ((B.profile w).stop _ c).mp tt)
    exact (Finset.mem_compl.mp hd) ((sector_mem w _).mpr ⟨c,tt⟩)
  refine ⟨d,B.omitted_eq w hp hd,nf,mul_right_cancel₀ Real.pi_ne_zero ?_⟩
  linarith [B.mass_one_gap w hp hd,(flat w d).mp nf]

theorem mark_iff (hp : Active w p) :
    Mark w p ↔ ∃ d : Fiber D p, ¬ EndpointGeometry.IsCorner w d.val := by
  constructor
  · intro m
    rcases B.mass_off w hp m.2.1 with ⟨_,two⟩|⟨d,_,n,_⟩
    · linarith [m.2.2]
    exact ⟨d,n⟩
  rintro ⟨d,n⟩
  have nc : p ∉ corners w := fun a => n (B.sharp w a _ d.property)
  refine ⟨hp,nc,?_⟩
  rcases B.mass_off w hp nc with ⟨em,_⟩|⟨_,_,_,m⟩
  · have : d ∈ omitted w p := Finset.mem_compl.mpr (fun c => n ((sector_mem w d).mp c).2)
    simp [em] at this
  exact m

end Tiling

end
end PolygonDissection.Research.RowGraph
