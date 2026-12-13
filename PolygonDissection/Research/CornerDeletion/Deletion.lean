import PolygonDissection.Research.CornerDeletion.Components

/-! # Deleting a set of sources

The remaining edges are a subtype of the original occurrences. We keep
the original vertex labels but take components only on the complement
of the deleted set. In particular a surviving isolated vertex is counted.
No connectivity is needed for the Euler formula. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafVDComponent LeafTreeSupport
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (u v : E → V) (D : Finset V)

abbrev Kept := {e : E // u e ∉ D}

def remaining : Finset (Finset V) :=
  components (fun e : Kept u D => u e.val) (fun e => v e.val) Dᶜ

/-- Vertex count minus edge count, with the sign retained even for a
component of cycle rank greater than one. -/
def euler (V E : Type*) [Fintype V] [Fintype E] : ℤ :=
  (Fintype.card V : ℤ) - Fintype.card E

def excess : ℤ := ∑ x ∈ D, ((degree u v x : ℤ) - 1)

def ForestAfter : Prop :=
  ∀ x ∉ D, rank (fun e : Kept u D => u e.val) (fun e => v e.val) x = 0

/-- Each original component meets the deletion set. -/
def MeetsEveryComponent : Prop := ∀ x, ∃ d ∈ D, Connected u v d x

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem meets_of_connected (hD : D.Nonempty) (all : ∀ x y, Connected u v x y) :
    MeetsEveryComponent u v D := by
  obtain ⟨d,hd⟩ := hD
  exact fun x => ⟨d,hd,all d x⟩

variable (away : ∀ e, v e ∉ D)
local notation "a" => (fun e : Kept u D => u (Subtype.val e))
local notation "b" => (fun e : Kept u D => v (Subtype.val e))

include away in
omit [Fintype E] in
theorem remaining_subset {C : Finset V} (hC : C ∈ remaining u v D) : C ⊆ Dᶜ :=
  component_subset a b Dᶜ (fun e => Finset.mem_compl.mpr e.property)
    (fun e => Finset.mem_compl.mpr (away e.val)) hC

include away in
omit [Fintype E] in
theorem sum_remaining {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ C ∈ remaining u v D, ∑ x ∈ C, f x = ∑ x ∈ Dᶜ, f x :=
  sum_components a b Dᶜ (fun e => Finset.mem_compl.mpr e.property)
    (fun e => Finset.mem_compl.mpr (away e.val)) f

omit [Fintype V] [Fintype E] in
theorem sum_at_vertex {M : Type*} [AddCommMonoid M] (x : V)
    (m : M) :
    (∑ y ∈ D, @ite M (x = y) (Classical.typeDecidableEq V x y) m 0) = if x ∈ D then m else 0 := by
  by_cases h : x ∈ D
  · rw [if_pos h,Finset.sum_eq_single_of_mem x h]
    · simp
    · intro y _ ne; simp [Ne.symm ne]
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun y hy => if_neg (fun eq : x = y => h (eq.symm ▸ hy)))

include away in
omit [Fintype V] in
theorem sum_degree_deleted :
    ∑ x ∈ D, degree u v x = (Finset.univ.filter (fun e => u e ∈ D)).card := by
  unfold degree
  rw [Finset.sum_comm]
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib]
  rw [sum_at_vertex,sum_at_vertex,if_neg (away e),add_zero]

include away in
theorem euler_after :
    (Dᶜ.card : ℤ) - Fintype.card (Kept u D) = euler V E + excess u v D := by
  have edges := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun e => u e ∈ D)
  have vertices := Finset.card_le_univ D
  unfold euler excess Kept
  rw [Finset.sum_sub_distrib,← Nat.cast_sum,sum_degree_deleted u v D away,
    Finset.sum_const,nsmul_eq_mul,mul_one,Fintype.card_subtype,Finset.card_compl]
  rw [Finset.card_univ] at edges
  omega

include away in
/-- The Euler half of corner deletion, with its equality criterion. -/
theorem euler_le_remaining :
    euler V E + excess u v D ≤ (remaining u v D).card ∧
    (euler V E + excess u v D = (remaining u v D).card ↔ ForestAfter u v D) := by
  rw [← euler_after u v D away]
  simpa only [remaining,ForestAfter,Finset.mem_compl] using
    euler_bound a b Dᶜ (fun e => Finset.mem_compl.mpr e.property)
      (fun e => Finset.mem_compl.mpr (away e.val))

omit [Fintype E] in
theorem kept_iff {C : Finset V} (hC : C ∈ remaining u v D) (e : E) (he : u e ∉ D) :
    u e ∈ C ↔ v e ∈ C := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hC
  rw [mem_component,mem_component]
  exact edge_connected_iff a b x ⟨e,he⟩

include away in
omit [Fintype E] in
/-- The first entrance of a path from a deleted vertex into a surviving
component must use a deleted edge directed into that component. -/
theorem exists_cut (hits : MeetsEveryComponent u v D)
    {C : Finset V} (hC : C ∈ remaining u v D) : ∃ e, u e ∈ D ∧ v e ∈ C := by
  by_contra! no
  have step (e : E) : u e ∈ C ↔ v e ∈ C := by
    by_cases h : u e ∈ D
    · exact iff_of_false (fun k => Finset.mem_compl.mp (remaining_subset u v D away hC k) h) (no e h)
    · exact kept_iff u v D hC e h
  have stable {x y : V} (h : Connected u v x y) : x ∈ C ↔ y ∈ C := by
    induction h with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
      · exact ih.trans (step e)
      · exact ih.trans (step e).symm
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hC
  have inside : x ∈ C := hx ▸ (mem_component a b x x).mpr .refl
  obtain ⟨d,hd,path⟩ := hits x
  exact Finset.mem_compl.mp (remaining_subset u v D away hC ((stable path).mpr inside)) hd

end
end PolygonDissection.Research.CornerDeletion
