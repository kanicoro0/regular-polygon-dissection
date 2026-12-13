import PolygonDissection.Research.RowGraph.Through

/-! # Euler accounting on the same subdivision that supplies the rows -/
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

open CellKernelCount LeafRealAngleFiber

def places := w.vertices.filter (Active w)

def marks := w.vertices.filter (Mark w)

theorem mem_places : p ∈ places w ↔ Active w p :=
  Finset.mem_filter.trans ⟨And.right,fun a => ⟨active_vertex w a,a⟩⟩

theorem mem_marks : p ∈ marks w ↔ Mark w p :=
  Finset.mem_filter.trans ⟨And.right,fun a => ⟨active_vertex w a.1,a⟩⟩

def Surplus : Prop :=
  (∑ p : ↥w.vertices, (degree D p.val - 2)) + 2 = 2 * Fintype.card K

theorem intrinsic_finite (w : Raw (withExterior H P)) : Finite (IntrinsicCorner P) :=
  Finite.of_injective _ (LeafRealAngleFiber.raw_injective w.data w.cornerEquivalence)

theorem corner_total : ∑ p ∈ w.vertices, (S p).card = Nat.card (IntrinsicCorner P) := by
  letI : Finite (IntrinsicCorner P) := intrinsic_finite w
  letI := Fintype.ofFinite (IntrinsicCorner P)
  letI : Fintype (RealCorner (Q := withExterior H P)) := ‹Fintype (IntrinsicCorner P)›
  have E (p : Plane) : (S p).card =
      ∑ c : IntrinsicCorner P, if c.val.2 = p then (1 : ℕ) else 0 :=
    (local_degree D w.cornerEquivalence w.corner_coordinates p).symm
  simp_rw [E]
  rw [Finset.sum_comm,Nat.card_eq_fintype_card]
  conv_rhs => rw [← Finset.card_univ,Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro c _
  have hp := active_vertex w ((active_piece w).mpr ⟨c.val.1,c.property⟩)
  rw [Finset.sum_ite_eq,if_pos hp]

include B

/-- Euler via face turns on the subdivision used for the row graph. -/
theorem with_surplus : ∃ w : Raw (withExterior H P), Surplus w :=
  Secant.dissection H P B.host B.pieces B.cover B.disjoint

theorem local_count (hv : p ∈ w.vertices) :
    (degree D p - 2) + (if Active w p then 2 else 0) =
    (S p).card + (if trueCorner H p then 1 else 0) + (if Mark w p then 1 else 0) := by
  have star : degree D p = Fintype.card (Fiber D p) := by
    rw [degree_eq_card, Nat.card_eq_fintype_card]
  have le : 2 ≤ degree D p := by
    obtain ⟨d,hd⟩ := (w.fiber_nonempty p hv).some
    exact degree_ge_two D p d hd
  have c := omit_count w p
  rw [← B.mem_corners w]
  by_cases act : Active w p
  · rw [if_pos act]
    by_cases co : p ∈ corners w
    · obtain ⟨d,ds,de⟩ := (B.profile w).cover _ co
      have g := B.omitted_eq w act (d := ⟨d,ds⟩) (Finset.mem_compl.mpr (fun e =>
        ((sector_mem w _).mp e).1 de))
      rw [if_pos co, if_neg (show ¬Mark w p from fun e => e.2.1 co)]
      rw [g, Finset.card_singleton] at c
      omega
    rw [if_neg co]
    rcases B.mass_off w act co with ⟨em,two⟩|⟨d,one,_,equal⟩
    · rw [em,Finset.card_empty] at c
      rw [if_neg (show ¬Mark w p from fun e => by linarith [e.2.2])]
      omega
    rw [one,Finset.card_singleton] at c
    rw [if_pos (show Mark w p from ⟨act,co,equal⟩)]
    omega
  have nc : p ∉ corners w := fun cp => act (B.active_corner w cp)
  rw [if_neg act,if_neg nc,if_neg (show ¬Mark w p from fun e => act e.1),
    Finset.not_nonempty_iff_eq_empty.mp act,Finset.card_empty,star,B.inactive_degree w hv act]

theorem euler (count : Surplus w) :
    2 * (places w).card + 2 * Fintype.card K =
      Nat.card (IntrinsicCorner P) + (corners w).card + (marks w).card + 2 := by
  have eq := Finset.sum_congr (s₁ := w.vertices) rfl (fun _ hp => B.local_count w hp)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,corner_total,
    Finset.sum_boole,Finset.sum_boole] at eq
  have e : (∑ p ∈ w.vertices, if Active w p then 2 else 0) = 2 * (places w).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
    rfl
  rw [e] at eq
  unfold Surplus at count
  rw [← Finset.sum_subtype w.vertices (fun _ => Iff.rfl) (fun p => degree D p - 2)] at count
  simp only [Nat.cast_id] at eq
  change _ = Nat.card (IntrinsicCorner P) + (corners w).card + (marks w).card at eq
  omega

end Tiling

end
end PolygonDissection.Research.RowGraph
