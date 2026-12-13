import PolygonDissection.LeafComponentRestriction

/-! # Euler characteristic of a finite multigraph on an active vertex set

The edge type counts occurrences, including parallel edges and loops. The
active set contains both endpoints of every edge. Isolated active vertices
give singleton components. We use the project's incidence connectivity and
cycle rank, with no valency or embedding assumption. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafVDComponent
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] (u v : E → V)

/-- The finite version of the component key used in ShortEuler. -/
def component (x : V) : Finset V := Finset.univ.filter (Connected u v x)

omit [DecidableEq V] in
@[simp] theorem mem_component (x y : V) :
    y ∈ component u v x ↔ Connected u v x y := by simp [component]

omit [DecidableEq V] in
theorem component_eq_iff (x y : V) :
    component u v y = component u v x ↔ Connected u v x y := by
  constructor
  · intro eq
    have hy : y ∈ component u v y := (mem_component ..).mpr .refl
    rwa [eq,mem_component] at hy
  · intro h
    ext z
    simp only [mem_component]
    exact (connected_iff_of_reach u v x h z).symm

def components (A : Finset V) : Finset (Finset V) := A.image (component u v)

variable (A : Finset V) (hu : ∀ e, u e ∈ A) (hv : ∀ e, v e ∈ A)
include hu hv in
theorem component_subset {C : Finset V} (h : C ∈ components u v A) : C ⊆ A := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
  intro x hx
  rw [mem_component] at hx
  induction hx with
  | refl => exact hr
  | tail _ step _ =>
    obtain ⟨e,⟨_,rfl⟩|⟨rfl,_⟩⟩ := step
    · exact hv e
    · exact hu e

include hu hv in
theorem sum_components {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ C ∈ components u v A, ∑ x ∈ C, f x = ∑ x ∈ A, f x := by
  have maps (x) (hx : x ∈ A) : component u v x ∈ components u v A :=
    Finset.mem_image_of_mem _ hx
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to maps f)
  apply Finset.sum_congr rfl
  intro C hC
  have sub := component_subset u v A hu hv hC
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hC
  apply congrArg (fun B : Finset V => ∑ x ∈ B, f x)
  ext x
  rw [Finset.mem_filter,component_eq_iff,← mem_component]
  exact ⟨fun h => ⟨sub h,h⟩,And.right⟩

variable [Fintype E]

/-- Euler characteristic on a specified set of vertices (edges counted
by their sources). Applied to a component, this is its vertex count
minus its internal edge count. -/
def chi (u : E → V) (C : Finset V) : ℤ :=
  (C.card : ℤ) - (Finset.univ.filter (fun e => u e ∈ C)).card

theorem chi_component (x : V) : chi u (component u v x) = 1 - (rank u v x : ℤ) := by
  have bound := ReducedIncidence.connected_edge_lower_bound (K := ℚ)
    (base u v x) (src u v x) (dst u v x) (connected u v x)
  have vert : (component u v x).card = Fintype.card (CV u v x) := by
    rw [Fintype.card_subtype]; rfl
  have edge : (Finset.univ.filter (fun e => u e ∈ component u v x)).card = Fintype.card (CE u v x) := by
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext e; simp
  unfold chi rank
  rw [vert,edge,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

include hu hv in
theorem sum_chi :
    ∑ C ∈ components u v A, chi u C = (A.card : ℤ) - Fintype.card E := by
  have verts := sum_components u v A hu hv (fun _ => (1 : ℤ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at verts
  have maps (e : E) (_ : e ∈ Finset.univ) : component u v (u e) ∈ components u v A :=
    Finset.mem_image_of_mem _ (hu e)
  have edges := Finset.sum_fiberwise_of_maps_to maps (fun _ => (1 : ℤ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at edges
  unfold chi
  rw [Finset.sum_sub_distrib,verts,← edges]
  congr 1
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hC
  simp only [component_eq_iff,mem_component]

include hu hv in
/-- Equality means every active component has cycle rank zero. This
criterion detects the two-edge cycle of a parallel pair as well. -/
theorem euler_bound :
    (A.card : ℤ) - Fintype.card E ≤ (components u v A).card ∧
    ((A.card : ℤ) - Fintype.card E = (components u v A).card ↔
      ∀ x ∈ A, rank u v x = 0) := by
  have le (C) (hC : C ∈ components u v A) : chi u C ≤ (1 : ℤ) := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hC
    rw [chi_component]; omega
  have total : (∑ _ ∈ components u v A, (1 : ℤ)) = (components u v A).card := by simp
  rw [← sum_chi u v A hu hv,← total]
  refine ⟨Finset.sum_le_sum le, (Finset.sum_eq_sum_iff_of_le le).trans ?_⟩
  constructor
  · intro h x hx
    have eq := h _ (Finset.mem_image_of_mem (component u v) hx)
    rw [chi_component] at eq; omega
  · intro h C hC
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hC
    rw [chi_component,h x hx]; simp

end
end PolygonDissection.Research.CornerDeletion
