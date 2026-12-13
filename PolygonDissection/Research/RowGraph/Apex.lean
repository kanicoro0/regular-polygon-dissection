import PolygonDissection.Research.RowGraph.SplitSides
import PolygonDissection.Research.RowGraph.Normalize

/-! # Owners at the vertices of a regular triangle

The assignment uses only coverage, the number of owners and a
strict comparison of the diameter with the altitude. It does not
assume that any corner is unsplit, or that a piece is convex.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open RegularHull
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane} {L : ℝ}

/-- Every pair of distinct vertices of a regular triangle forms a side. -/
theorem triangle_side (s : SimplePolygon H) (u : Convex ℝ H) (a : Regular H 3 L)
    {p q : Plane} (hp : trueCorner H p) (hq : trueCorner H q) (ne : p ≠ q) :
    trueEdge H p q := by
  obtain ⟨c,x,hx,_,rfl⟩ := (characterization a.size).mp ⟨s,u,a⟩
  obtain ⟨i,rfl⟩ := listed c hx a.size hp
  obtain ⟨j,rfl⟩ := listed c hx a.size hq
  have f : ∀ t r : Fin 3, t = r ∨ r = ProblemStatement.next t ∨ t = ProblemStatement.next r :=
    by decide
  rcases f i j with rfl|rfl|eq
  · exact (ne rfl).elim
  · exact side_true c hx a.size _
  rw [eq]
  exact reverse (side_true c hx a.size _)

/-- A uniform strict upper bound on the diameters of the actual pieces. -/
def BelowAltitude (P : K → Set Plane) (L : ℝ) :=
  ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, 4 * sqDist x y < 3 * L^2

namespace Tiling
variable (B : Tiling H P) (w : Raw (withExterior H P))
variable (a : Regular H 3 L) (size : Fintype.card K = 3) (small : BelowAltitude P L)
include B a

omit [Fintype K] in
theorem distance {x y : Plane} (hx : trueCorner H x) (hy : trueCorner H y) (ne : x ≠ y) :
    sqDist x y = L^2 := by
  have h := a.length _ _ (triangle_side B.host B.convex a hx hy ne)
  rw [← h,Real.sq_sqrt (by unfold sqDist; positivity)]

omit [Fintype K] in
theorem altitude {x y z p : Plane} (hx : trueCorner H x) (hy : trueCorner H y)
    (hz : trueCorner H z) (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (hp : p ∈ segment ℝ x y) : 3 * L^2 ≤ 4 * sqDist z p := by
  obtain ⟨s,t,_,_,one,rfl⟩ := hp
  have eq : s • x + t • y = ProblemNormalization.mix x y t := by
    rw [ProblemNormalization.mix_eq_smul,show 1-t=s by linarith]
  rw [eq,ProblemNormalization.sqDist_mix,B.distance a hz hx zx,B.distance a hz hy zy,
    B.distance a hx hy xy]
  nlinarith only [sq_nonneg ((1-2*t)*L)]

include small

omit [Fintype K] in
theorem one_apex {x y : Plane} (hx : trueCorner H x) (hy : trueCorner H y)
    {i : K} (p : x ∈ P i) (q : y ∈ P i) : x = y := by
  by_contra ne
  have e := small _ _ p _ q
  rw [B.distance a hx hy ne] at e
  nlinarith [sq_nonneg L]

include size

theorem apex_assignment : ∃ g : ↥(corners w) ≃ K, ∀ x, x.val ∈ P (g x) := by
  have ex (x : ↥(corners w)) : ∃ j, x.val ∈ P j := by
    apply Set.mem_iUnion.mp
    rw [B.cover]
    exact B.host.1.isClosed.frontier_subset ((B.mem_corners w).mp x.property).1
  choose g hg using ex
  have inj : Function.Injective g := by
    intro x y e
    have h := hg x
    rw [e] at h
    exact Subtype.ext (B.one_apex a small ((B.mem_corners w).mp x.property)
      ((B.mem_corners w).mp y.property) h (hg y))
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,by rw [Fintype.card_coe,B.intrinsic_count w,a.count,size]⟩
  exact ⟨Equiv.ofBijective g bij,hg⟩

include w

theorem assigned (i : K) : ∃ p, trueCorner H p ∧ p ∈ P i := by
  obtain ⟨g,hg⟩ := B.apex_assignment w a size small
  obtain ⟨p,rfl⟩ := g.surjective i
  exact ⟨_,(B.mem_corners w).mp p.property,hg p⟩

theorem unsplit {x : Plane} (hx : trueCorner H x) {i j : K} (p : x ∈ P i) (q : x ∈ P j) :
    i = j := by
  obtain ⟨g,hg⟩ := B.apex_assignment w a size small
  obtain ⟨u,rfl⟩ := g.surjective i
  obtain ⟨v,rfl⟩ := g.surjective j
  have eq (s : ↥(corners w)) (t : x ∈ P (g s)) : s.val = x :=
    B.one_apex a small ((B.mem_corners w).mp s.property) hx (hg s) t
  exact congrArg g (Subtype.ext ((eq u p).trans (eq v q).symm))

theorem at_one_end {x y p : Plane} (hx : trueCorner H x) (hy : trueCorner H y)
    (ne : x ≠ y) {i : K} (hp : p ∈ segment ℝ x y) (q : p ∈ P i) :
    x ∈ P i ∨ y ∈ P i := by
  obtain ⟨z,hz,k⟩ := B.assigned w a size small i
  by_cases zx : z = x
  · exact .inl (zx ▸ k)
  by_cases zy : z = y
  · exact .inr (zy ▸ k)
  exact ((not_le.mpr (small _ _ k _ q)) (B.altitude a hx hy hz ne zx zy hp)).elim

variable (h : RayUnique w)
local notation "σ" => follow w h

omit size in
theorem apex_split (s : Side w) : s ∈ splitSides w h := by
  apply (mem_split w h).mpr
  intro eq
  have real := B.chain_real w h (s := s) (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
    (lead_ne w h s)
  obtain ⟨i,t⟩ := Option.ne_none_iff_exists'.mp real
  have p := B.step_inside w t (left_mem_segment ..)
  have q := B.step_inside w t (right_mem_segment ..)
  rw [follow_point] at p
  rw [← follow_point w h,eq] at q
  have v := B.true_side w s.property
  exact v.1 (B.one_apex a small v.2.1 v.2.2.1 q p)

omit size in
theorem three_splits : (splitSides w h).card = 3 := by
  have all : splitSides w h = Finset.univ := Finset.eq_univ_of_forall (B.apex_split w a small h)
  rw [all,Finset.card_univ,← Nat.card_eq_fintype_card,B.side_count w,B.intrinsic_count w,a.count]

theorem arm_cycle (count : Surplus w) (s : Side w) : σ (σ (σ s.val)) = s.val := by
  have le := B.mark_bound w count
  have low := B.three_splits w a small h
  have sp := B.apex_split w a small h s
  rcases B.chain_short w h (by omega) s sp with yes|long
  · exact yes
  have eq (x) (ne : x ≠ s.val) (t : (σ).SameCycle s.val x) :=
    Option.ne_none_iff_exists'.mp (B.chain_real w h (s := s) t ne)
  have v := lead_ne w h s
  have u := (mem_split w h).mp sp
  obtain ⟨i,e⟩ := eq _ v (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
  obtain ⟨j,f⟩ := eq _ u (Equiv.Perm.sameCycle_apply_right.mpr
    (Equiv.Perm.sameCycle_apply_right.mpr .rfl))
  have n : σ (σ (σ s.val)) ≠ s.val := by
    intro t
    exact v ((congrArg (σ) t.symm).trans long)
  obtain ⟨k,g⟩ := eq _ n (Equiv.Perm.sameCycle_apply_right.mpr
    (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)))
  have x := B.step_inside w e (left_mem_segment ..)
  have y := B.step_inside w g (right_mem_segment ..)
  rw [follow_point] at x
  rw [← follow_point w h,long] at y
  have v := B.true_side w s.property
  have mem := B.step_inside w f (left_mem_segment ..)
  have seg := B.step_segment w h (s := s) (j := σ (σ s.val))
    (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl))
  rcases B.at_one_end w a size small v.2.2.1 v.2.1 v.1.symm seg mem with t|t
  · have je := B.unsplit w a size small v.2.2.1 t x
    exact (follow_owner w h (σ s.val) (by rw [f,e,je])).elim
  have je := B.unsplit w a size small v.2.1 t y
  exact (follow_owner w h (σ (σ s.val)) (by rw [g,f,je])).elim

end Tiling

end
end PolygonDissection.Research.RowGraph
