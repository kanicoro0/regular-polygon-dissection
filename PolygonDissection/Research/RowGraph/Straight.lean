import PolygonDissection.Research.RowGraph.Banks
import PolygonDissection.Research.EndpointGeometry.Germs

/-! # Straight circuits on the actual subdivision

Retain the exterior for now. A step of a straight circuit goes from
an incoming true edge to the preceding non-flat sector in the rotation.
This is exactly the existing full local involution on endpoint flags.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry
open scoped Classical
noncomputable section

variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

/-- The cyclic reading order, before cutting at the exterior. -/
def follow : Equiv.Perm X := (truePerm D).trans (sectorPerm w h).symm

local notation "σ" => follow w h

theorem follow_flag (x : X) : fullJoin w h (x,true) = (σ x,false) := rfl

theorem prior_flag (x : X) : fullJoin w h (x,false) = ((σ).symm x,true) := rfl

theorem follow_point (x : X) : w.edges.p (σ x) = w.edges.q x :=
  fullJoin_foot w h (x,true)

theorem follow_owner (x : X) : w.edges.owner (σ x) ≠ w.edges.owner x :=
  fullJoin_owner_ne w h (x,true)

theorem follow_corner (x : X) : sectorPerm w h (σ x) = truePerm D x :=
  (sectorPerm w h).apply_symm_apply _

theorem follow_exact {x y : X} (rev : reverseEnds w x y) :
    σ x = y ∧ σ y = x :=
  ⟨congrArg Prod.fst (fullJoin_exact w h rev true),
   congrArg Prod.fst (fullJoin_exact w h (x := y) (y := x) ⟨rev.2.symm,rev.1.symm⟩ true)⟩

theorem exact_iff_return (x : X) : reverseEnds w x (σ x) ↔ σ (σ x) = x := by
  refine ⟨fun e => (follow_exact w h e).2,fun e => ⟨?_,(follow_point w h x).symm⟩⟩
  rw [← follow_point w h,e]

def chord (x : X) := vector (w.edges.p x) (w.edges.q x)

theorem vector_ne_zero {a b : Plane} (ne : a ≠ b) : vector a b ≠ 0 := by
  intro eq
  exact ne (Prod.ext (sub_eq_zero.mp (show b.1-a.1 = 0 from congrArg Complex.re eq)).symm
    (sub_eq_zero.mp (show b.2-a.2 = 0 from congrArg Complex.im eq)).symm)

theorem chord_ne (x : X) : chord w x ≠ 0 := vector_ne_zero (w.edges.edge x).1

theorem vector_reverse (a b : Plane) : vector b a = -vector a b := by
  apply Complex.ext <;> simp [vector]

theorem same_direction {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (eq : a.arg = b.arg) :
    ∃ r : ℝ, 0 < r ∧ b = (r : ℂ) * a := by
  refine ⟨‖b‖/‖a‖, div_pos (norm_pos_iff.mpr hb) (norm_pos_iff.mpr ha),?_⟩
  rw [Complex.ofReal_div]
  exact ((Complex.arg_eq_arg_iff ha hb).mp eq).symm

open LeafTrueRuns CellKernelIntervals GeometricSubdivision LocalPolygonGeometry
open CellIncidence CellEdgeGraph LeafRigidCorners CellFaceOrder

include h in
/-- A true corner starting somewhere on a subdivided run, pointing
along that run, must be the run's own start or lie at its far end.
An arbitrary raw vertex in the interior need not be a corner of
the run's owner. -/
theorem departure_on_run {i : Option K} {a l : O} {m : ℕ} (y : X)
    (run : Run D (trueCorner (Q i)) a l m) (own : a.1 = i)
    (atY : w.edges.p y ∈ edgeSet (w.data.start a) (w.data.finish l))
    (dir : (ray D a).arg = (ray D y.val).arg) :
    a = y.val ∨ w.edges.p y = w.data.finish l := by
  have cell (z : O) (e : (ray D z).arg = (ray D y.val).arg)
      (p : w.edges.p y ∈ edgeSet (w.data.start z) (w.data.finish z)) :
      z = y.val ∨ w.edges.p y = w.data.finish z := by
    have v : w.edges.p y ∈ w.vertices := by
      rw [← Finset.mem_coe,← w.start_range]
      exact ⟨y.val,rfl⟩
    have t : w.edges.p y ∈ occurrenceSet w.v w.s z ∩ (w.vertices : Set Plane) :=
      ⟨(occurrence_support D z).symm ▸ p,v⟩
    rw [cell_endpoints D w.vertices w.exactParams z] at t
    exact Or.imp_left (fun q => same_ray w h q.symm e) t
  induction run with
  | single z => exact cell z dir atY
  | @step z l m mid tail ih =>
    obtain ⟨c,hc,hx,hy,_,_⟩ := LeafTrueRunSegments.trueRun_chord D w.vertices w.size w.distinct
      w.boundary w.intersections w.exactParams w.vertex_mem i tail own
    obtain ⟨r,hr,s,t⟩ := LeafStraightRuns.raw_flat_forward D w.vertices w.size w.distinct
      w.boundary w.intersections w.exactParams w.vertex_mem z (own.symm ▸ mid)
    have rayEq : ray D (w.data.phi z) = (r : ℂ) * ray D z := by
      apply Complex.ext <;> simp only [ray,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,add_zero,w.data.phi_endpoint] <;> assumption
    have dir' : (ray D (w.data.phi z)).arg = (ray D y.val).arg := by
      rw [rayEq,Complex.arg_real_mul _ hr,dir]
    have ne : w.data.phi z ≠ y.val := by
      intro e
      apply mid
      rw [← w.data.phi_endpoint]
      have v := y.property
      rw [← e] at v
      rw [← own]
      exact v
    rw [w.data.phi_endpoint] at hx hy
    have split := LeafTrueRunSegments.positive_join_cover (w.data.start z) (w.data.finish z)
      (w.data.finish l) (c*r) (mul_pos hc hr) (by rw [hx,s,mul_assoc]) (by rw [hy,t,mul_assoc])
    rcases split atY with left|right
    · rcases cell _ dir left with e|e
      · exact .inl e
      exact (ne (same_ray w h ((w.data.phi_endpoint z).trans e.symm) dir')).elim
    rw [← w.data.phi_endpoint] at right
    exact .inr ((ih own right dir').resolve_left ne)

include h in
/-- The half-open true edges of any one directed line are disjoint. -/
theorem departure {x y : X} (dir : (chord w x).arg = (chord w y).arg)
    (atY : w.edges.p y ∈ edgeSet (w.edges.p x) (w.edges.q x))
    (ne : w.edges.p y ≠ w.edges.q x) : x = y := by
  have last : w.edges.q x = w.data.finish (trueLast D x) := nextTrue_point D x
  rw [last] at atY ne
  rw [chord,chord,first_ray,first_ray] at dir
  exact Subtype.ext ((departure_on_run w h y (trueRun_spec D x).1 rfl atY dir).resolve_right ne)

/-- At an uncut join the intermediate sector is either genuine
(a change of bank) or flat (a mark on the same bank). -/
def Fold (x : X) := IsCorner w (w.data.rho (σ x).val)

theorem germ_follow (x : X) :
    germ w (x,true) = if Fold w h x then (σ x).val else w.data.rho (σ x).val := by
  change w.data.rho.symm (truePerm D x).val = _
  rw [← follow_corner w h]
  change w.data.rho.symm (nextSector w h (σ x)).val = _
  unfold Fold nextSector
  split <;> simp_all

theorem fold_iff_germ (x : X) : Fold w h x ↔ germ w (x,true) = (σ x).val := by
  rw [germ_follow]
  split
  · simp [*]
  · exact iff_of_false ‹_› (w.data.rho_ne _)

theorem incoming_arg (x : X) : (-chord w x).arg = (ray D (germ w (x,true))).arg := by
  rw [chord,← vector_reverse]
  exact germ_ray w (x,true)

theorem fold_ratio (x : X) (turn : Fold w h x) :
    ∃ c : ℝ, c < 0 ∧ chord w (σ x) = (c : ℂ) * chord w x := by
  have arg := incoming_arg w x
  rw [(fold_iff_germ w h x).mp turn,← first_ray] at arg
  obtain ⟨k,hk,eq⟩ := same_direction (neg_ne_zero.mpr (chord_ne w x)) (chord_ne w _) arg
  exact ⟨-k,neg_neg_of_pos hk,by rw [eq,Complex.ofReal_neg,mul_neg,neg_mul]⟩

theorem straight_ratio (x : X) (mark : ¬Fold w h x) :
    ∃ c : ℝ, 0 < c ∧ chord w (σ x) = (c : ℂ) * chord w x := by
  have arg := incoming_arg w x
  rw [germ_follow w h,if_neg mark] at arg
  obtain ⟨k,hk,eq⟩ := (flat_ray w _).mp mark
  rw [Equiv.symm_apply_apply] at eq
  obtain ⟨r,hr,er⟩ := same_direction (neg_ne_zero.mpr (chord_ne w x)) (ray_ne D _) arg
  have f : (chord w (σ x)).arg = (ray D (σ x).val).arg := first_ray w _
  rw [eq,er,mul_neg (r:ℂ),neg_neg,Complex.arg_real_mul _ hk,Complex.arg_real_mul _ hr] at f
  exact same_direction (chord_ne w x) (chord_ne w _) f.symm

theorem follow_ratio (x : X) :
    ∃ c : ℝ, c ≠ 0 ∧ chord w (σ x) = (c : ℂ) * chord w x ∧ (c < 0 ↔ Fold w h x) := by
  by_cases turn : Fold w h x
  · obtain ⟨c,hc,e⟩ := fold_ratio w h x turn
    exact ⟨c,hc.ne,e,iff_of_true hc turn⟩
  · obtain ⟨c,hc,e⟩ := straight_ratio w h x turn
    exact ⟨c,hc.ne',e,iff_of_false (not_lt.mpr hc.le) turn⟩

theorem exact_fold {x y : X} (rev : reverseEnds w x y) : Fold w h x := by
  by_contra mark
  obtain ⟨c,hc,eq⟩ := straight_ratio w h x mark
  have back : chord w (σ x) = -chord w x := by
    rw [(follow_exact w h rev).1,chord,chord,←rev.2,←rev.1,vector_reverse]
  rw [back] at eq
  have zero : ((c:ℂ) + 1) * chord w x = 0 := by rw [add_mul,one_mul,← eq,neg_add_cancel]
  have bad : c + 1 = 0 := by exact_mod_cast (mul_eq_zero.mp zero).resolve_right (chord_ne w x)
  linarith

theorem fold_of_all_true (x : X) (sharp : AllTrueAt w (w.edges.q x)) :
    Fold w h x :=
  sharp _ ((w.data.rho_start _).trans (follow_point w h x))


end
end PolygonDissection.Research.RowGraph
