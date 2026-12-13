import PolygonDissection.Research.RowGraph.TreeProjection
import Mathlib.LinearAlgebra.AffineSpace.Combination

/-! # Exceptional angles and common finite supports

At each endpoint of an exceptional incidence there must be a second
exceptional owner. If at most two owners occur, both take the whole
source support bijectively onto the target support. Thus they carry
one centroid to the other. The argument applies to selected components
and uses no total-angle formula for individual pieces.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section


/-- A rigid motion carries the centroid of a nonempty support to the
centroid of its image, regardless of orientation. -/
theorem rigid_centroid (g : RigidMotion) (X : Finset Plane) (h : X.Nonempty) :
    g.toEquiv (X.centroid ℝ id) = (X.image g.toEquiv).centroid ℝ id := by
  let A := asAffine g
  have eq : g.toEquiv = (A : Plane → Plane) := (coe_asAffine g).symm
  rw [eq,centroid_def,map_affineCombination X id _
    (sum_centroidWeights_eq_one_of_nonempty ℝ X h) A,← centroid_def]
  apply centroid_eq_of_inj_on_of_image_eq
  · exact fun _ _ _ _ e => (show Function.Injective A by rw [← eq]; exact g.toEquiv.injective) e
  · exact fun _ _ _ _ e => e
  simp

/-- One exceptional summand in a sum belonging to a subgroup
forces another one on the same fibre. -/
theorem second_summand {E G : Type*} [Fintype E] [AddCommGroup G]
    (w : E → G) {U : AddSubgroup G} (p : E → Prop) [DecidablePred p]
    (h : (∑ j, if p j then w j else 0) ∈ U) {e} (he : p e) (bad : w e ∉ U) :
    ∃ j, j ≠ e ∧ p j ∧ w j ∉ U := by
  by_contra! no
  rw [← add_sum_erase _ _ (mem_univ e),if_pos he] at h
  have rest : (∑ j ∈ univ.erase e, if p j then w j else 0) ∈ U := by
    apply U.sum_mem
    intro j hj
    split
    · exact no j (mem_erase.mp hj).1 ‹_›
    exact U.zero_mem
  exact bad (by simpa only [add_sub_cancel_right] using U.sub_mem h rest)

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
open LeafTreeSupport Aligned
variable {A : Subfield ℝ} {m n : ℕ} {L M : ℝ}
variable {U : AddSubgroup ℝ} {S : D.Cluster → Prop}

/-- Incidences on the selected components whose angles are outside U. -/
def exceptionalEdges (U : AddSubgroup ℝ) (S : D.Cluster → Prop) :=
  univ.filter fun e : D.E => S (D.cluster (D.source e)) ∧ D.angle e ∉ U

theorem mem_exceptionalEdges (e) : e ∈ D.exceptionalEdges U S ↔
    S (D.cluster (D.source e)) ∧ D.angle e ∉ U :=
  mem_filter.trans (and_iff_right (mem_univ _))

local notation "inc" => incident D.source D.target

theorem another_at (sums : ∀ x, demand D.source D.target D.angle x ∈ U)
    {x e} (he : e ∈ D.exceptionalEdges U S) (hx : inc x e) :
    ∃ j ∈ D.exceptionalEdges U S, inc x j ∧ D.owner e ≠ D.owner j := by
  obtain ⟨sel,bad⟩ := (D.mem_exceptionalEdges _).mp he
  have h := sums x
  rw [D.bipartite.demand_eq] at h
  have mass : angleSum D.source D.target D.angle x ∈ U := by
    split at h
    · exact U.neg_mem_iff.mp h
    exact h
  obtain ⟨j,ne,hj,b⟩ := second_summand D.angle (inc x) mass hx bad
  have eq (a) (ha : inc x a) : D.cluster (D.source a) = D.cluster x :=
    ha.elim (congrArg D.cluster) (fun g => (D.cluster_edge a).trans (congrArg D.cluster g))
  rw [eq e hx] at sel
  refine ⟨j,(D.mem_exceptionalEdges _).mpr (by rw [eq j hj]; exact ⟨sel,b⟩),hj,fun o => ne ?_⟩
  cases t : D.side x
  · exact D.leftCorner.injective (Subtype.ext (Prod.ext o.symm
      (((D.source_iff x t j).mp hj).trans ((D.source_iff x t e).mp hx).symm)))
  exact D.rightCorner.injective (Subtype.ext (Prod.ext o.symm
    (((D.target_iff x t j).mp hj).trans ((D.target_iff x t e).mp hx).symm)))

local notation "X" => fun e : D.E => D.point (D.source e)
local notation "Y" => fun e : D.E => D.point (D.target e)

/-- Every possible owner on a support with at most two labels
takes the full set of exceptional positions to the opposite one. -/
theorem two_support (sums : ∀ x, demand D.source D.target D.angle x ∈ U)
    {I : Finset K} (small : I.card ≤ 2)
    (cover : ∀ e ∈ D.exceptionalEdges U S, D.owner e ∈ I) {i : K} (hi : i ∈ I) :
    ((D.exceptionalEdges U S).image X).image (f i).toEquiv =
      (D.exceptionalEdges U S).image Y := by
  have full {e x} (he : e ∈ D.exceptionalEdges U S) (hx : inc x e) :
      ∃ j ∈ D.exceptionalEdges U S, inc x j ∧ D.owner j = i := by
    obtain ⟨j,hj,g,ne⟩ := D.another_at sums he hx
    have eq : {D.owner e,D.owner j} = I :=
      eq_of_subset_of_card_le (insert_subset (cover e he) (singleton_subset_iff.mpr (cover j hj)))
        (by rwa [card_pair ne])
    rw [← eq,mem_insert,mem_singleton] at hi
    exact hi.elim (fun h => ⟨e,he,hx,h.symm⟩) (fun h => ⟨j,hj,g,h.symm⟩)
  have step (e) (h : D.owner e = i) : (f i).toEquiv ((X) e) = (Y) e := by rw [← h]; rfl
  apply Subset.antisymm
  · rintro y h
    obtain ⟨_,hx,rfl⟩ := mem_image.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,g,o⟩ := full he (show inc (D.source e) e from .inl rfl)
    have p : (X) j = (X) e := (D.source_iff _ rfl j).mp g
    exact mem_image.mpr ⟨j,hj,(step _ o).symm.trans (congrArg (f i).toEquiv p)⟩
  intro y h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,g,o⟩ := full he (show inc (D.target e) e from .inr rfl)
  have p : (Y) j = (Y) e := (D.target_iff _ rfl j).mp g
  exact mem_image.mpr ⟨_,mem_image_of_mem X hj,(step _ o).trans p⟩

/-- If all exposed paths are selected, then at least three different
owners occur outside the prescribed angle group on this selection. -/
theorem selected_exceptional (a : Regular H m L) (b : Regular G n M)
    (ha : 2 / (m:ℝ) ∈ allowed A) (hb : 2 / (n:ℝ) ∈ allowed A)
    (out : M/L ∉ A) (sel : D.Selection S) :
    3 ≤ ((D.exceptionalEdges (allowed A) S).image D.owner).card := by
  by_contra! no
  let B := D.exceptionalEdges (allowed A) S
  obtain ⟨e,hs,bad,miss⟩ := D.exceptional_witness a b ha hb out sel
    ((B.image X).centroid ℝ id) ((B.image Y).centroid ℝ id)
  have he : e ∈ B := (D.mem_exceptionalEdges _).mpr ⟨hs,bad⟩
  have transfer := D.two_support (D.demand_allowed a b ha hb)
    (show (B.image D.owner).card ≤ 2 from Nat.le_of_lt_succ no)
    (S := S) (fun _ h => mem_image_of_mem _ h) (mem_image_of_mem _ he)
  apply miss
  exact (rigid_centroid (f (D.owner e)) (B.image X) ⟨_,mem_image_of_mem _ he⟩).trans
    (congrArg (fun Z : Finset Plane => Z.centroid ℝ id) transfer)

/-- Pieces with at least one true corner outside the given subgroup. -/
def exceptional (U : AddSubgroup ℝ) : Finset K :=
  (D.exceptionalEdges U (fun _ => True)).image D.owner

theorem mem_exceptional {U : AddSubgroup ℝ} (i : K) :
    i ∈ D.exceptional U ↔ ∃ e, D.owner e = i ∧ D.angle e ∉ U := by
  simp only [exceptional,mem_image,mem_exceptionalEdges,true_and,and_comm]

theorem three_exceptional (a : Regular H m L) (b : Regular G n M)
    (ha : 2 / (m:ℝ) ∈ allowed A) (hb : 2 / (n:ℝ) ∈ allowed A) (out : M/L ∉ A) :
    3 ≤ (D.exceptional (allowed A)).card :=
  D.selected_exceptional a b ha hb out D.select_all

theorem exceptional_all (a : Regular H m L) (b : Regular G n M)
    (ha : 2 / (m:ℝ) ∈ allowed A) (hb : 2 / (n:ℝ) ∈ allowed A) (out : M/L ∉ A)
    (three : Fintype.card K = 3) :
    D.exceptional (allowed A) = univ :=
  eq_univ_of_card _ (le_antisymm (card_le_univ _) (three.symm ▸ D.three_exceptional a b ha hb out))

theorem quarter_turn (A : Subfield ℝ) : (1:ℝ)/2 ∈ allowed A := by
  rw [allowed_iff,show (1:ℝ)/2*Real.pi = Real.pi/2 by ring,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  exact ⟨A.zero_mem,A.one_mem⟩

end Diagram
end
end PolygonDissection.Research.RowGraph
