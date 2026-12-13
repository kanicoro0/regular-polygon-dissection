import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Reduced incidence on finite multigraphs

Unbuilt standalone draft against Mathlib v4.19.0.
The root coordinate is omitted from the beginning. Reachability, not a
spanning tree or a simple path, gives surjectivity.
-/

noncomputable section
open scoped BigOperators

namespace PolygonDissection.ReducedIncidence

variable {K V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

def Adj (u v : E → V) (a b : V) : Prop :=
  ∃ e, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)

section Ring
variable [CommRing K]

def delta (r a : V) : {b : V // b ≠ r} → K :=
  fun b => if b.val = a then 1 else 0

theorem delta_root (r : V) : delta (K := K) r r = 0 := by
  funext b
  simp [delta, b.property]

def boundary (r : V) (u v : E → V) :
    (E → K) →ₗ[K] ({b : V // b ≠ r} → K) where
  toFun x := ∑ e, x e • (delta r (v e) - delta r (u e))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem boundary_single (r : V) (u v : E → V) (e : E) :
    boundary (K := K) r u v (fun f => if f = e then 1 else 0) =
      delta r (v e) - delta r (u e) := by
  change (∑ f, (if f = e then (1 : K) else 0) •
    (delta r (v f) - delta r (u f))) = _
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    simp [hf]
  · simp

/-- Coordinate form of the reduced boundary, for comparison with the
full incidence expression used by geometric ray parity. -/
theorem boundary_apply (r : V) (u v : E → V) (x : E → K)
    (a : {b : V // b ≠ r}) :
    boundary (K := K) r u v x a =
      ∑ e, x e * ((if v e = a.val then 1 else 0) -
        (if u e = a.val then 1 else 0)) := by
  simp [boundary,delta,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq_comm]

theorem adjacent_difference (r : V) (u v : E → V) {a b : V}
    (h : Adj u v a b) :
    delta (K := K) r b - delta r a ∈ (LinearMap.range (boundary (K := K) r u v)) := by
  obtain ⟨e,he|he⟩ := h
  · refine ⟨fun f => if f = e then 1 else 0, ?_⟩
    rw [boundary_single, he.1, he.2]
  · have hmem : delta (K := K) r (v e) - delta r (u e) ∈
        (LinearMap.range (boundary (K := K) r u v)) :=
      ⟨fun f => if f = e then 1 else 0, boundary_single r u v e⟩
    have hn := (LinearMap.range (boundary (K := K) r u v)).neg_mem hmem
    rw [he.1, he.2, neg_sub] at hn
    exact hn

theorem reachable_difference (r : V) (u v : E → V) {a b : V}
    (h : Relation.ReflTransGen (Adj u v) a b) :
    delta (K := K) r b - delta r a ∈ (LinearMap.range (boundary (K := K) r u v)) := by
  induction h with
  | refl => simp
  | @tail b c _ hbc ih =>
    have hstep := adjacent_difference (K := K) r u v hbc
    have hh := (LinearMap.range (boundary (K := K) r u v)).add_mem hstep ih
    have he : (delta (K := K) r c - delta r b) +
        (delta r b - delta r a) = delta r c - delta r a := by abel
    rwa [he] at hh

theorem root_reachable_delta (r : V) (u v : E → V) (a : V)
    (h : Relation.ReflTransGen (Adj u v) r a) :
    delta (K := K) r a ∈ (LinearMap.range (boundary (K := K) r u v)) := by
  simpa only [delta_root, sub_zero] using reachable_difference (K := K) r u v h

theorem surjective_boundary (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a) :
    Function.Surjective (boundary (K := K) r u v) := by
  intro y
  have hy : y = ∑ a : {b : V // b ≠ r}, y a • delta (K := K) r a.val := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, delta]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      have hn : b.val ≠ a.val := by
        intro h
        exact hab (Subtype.ext h.symm)
      simp [hn]
    · simp
  apply LinearMap.mem_range.mp
  rw [hy]
  exact Submodule.sum_mem _ (fun a _ =>
    (LinearMap.range (boundary (K := K) r u v)).smul_mem (y a)
      (root_reachable_delta r u v a.val (hconn a.val)))

end Ring

variable [Field K]

theorem kernel_dimension (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a) :
    Module.finrank K (LinearMap.ker (boundary (K := K) r u v)) +
      Fintype.card {b : V // b ≠ r} = Fintype.card E := by
  have h := (boundary (K := K) r u v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective_boundary (K := K) r u v hconn),
    finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h
  omega

theorem root_card (r : V) :
    Fintype.card {b : V // b ≠ r} + 1 = Fintype.card V := by
  have h := Fintype.card_subtype_compl (fun b : V => b = r)
  rw [Fintype.card_subtype_eq r] at h
  change Fintype.card {b : V // b ≠ r} = Fintype.card V - 1 at h
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- The boundary label map is linear and injective once a base circuit
is fixed to zero. Its range lies in the reduced incidence kernel.
All slot geometry is confined to these two hypotheses. -/
theorem boundary_count_bound {B : Type*} [Fintype B] [DecidableEq B]
    (r : V) (u v : E → V) (b₀ : B)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (p : ({b : B // b ≠ b₀} → K) →ₗ[K] (E → K))
    (hinj : Function.Injective p)
    (hker : (LinearMap.range p) ≤ (LinearMap.ker (boundary (K := K) r u v))) :
    Fintype.card B + Fintype.card V ≤ Fintype.card E + 2 := by
  have hd := kernel_dimension (K := K) r u v hconn
  have hv := root_card r
  have hb := root_card b₀
  have hp := p.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card] at hp
  have hle := Submodule.finrank_mono hker
  rw [hp] at hle
  omega


/-- The planar face-parity theorem supplies an injective parametrization
of the entire kernel by the labels of the bounded faces. -/
theorem face_count_identity {F : Type*} [Fintype F]
    (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (p : (F → K) →ₗ[K] (E → K))
    (hinj : Function.Injective p)
    (hker : (LinearMap.range p) = (LinearMap.ker (boundary (K := K) r u v))) :
    Fintype.card F + Fintype.card V = Fintype.card E + 1 := by
  have hd := kernel_dimension (K := K) r u v hconn
  have hv := root_card r
  have hp := p.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card, hker] at hp
  omega

include K in
/-- A connected multigraph has at least |V|-1 edge occurrences. -/
theorem connected_edge_lower_bound (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  have hd := kernel_dimension (K := K) r u v hconn
  have hv := root_card r
  omega


/-- Extension of root-deleted vertex labels by zero. -/
def extendZero (r : V) (x : {b : V // b ≠ r} → K) (a : V) : K :=
  if h : a = r then 0 else x ⟨a,h⟩

theorem extendZero_root (r : V) (x : {b : V // b ≠ r} → K) :
    extendZero r x r = 0 := by simp [extendZero]

theorem extendZero_nonroot (r : V) (x : {b : V // b ≠ r} → K)
    (a : {b : V // b ≠ r}) : extendZero r x a.val = x a := by
  simp [extendZero, a.property]

/-- The transpose incidence operation, presented without matrices. -/
def potential (r : V) (u v : E → V) :
    ({b : V // b ≠ r} → K) →ₗ[K] (E → K) where
  toFun x e := extendZero r x (v e) - extendZero r x (u e)
  map_add' x y := by
    funext e
    by_cases hu : u e = r <;> by_cases hv : v e = r <;>
      simp [extendZero, hu, hv, Pi.add_apply] <;> abel
  map_smul' c x := by
    funext e
    by_cases hu : u e = r <;> by_cases hv : v e = r <;>
      simp [extendZero, hu, hv, Pi.smul_apply, smul_eq_mul] <;> ring

theorem potential_injective (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a) :
    Function.Injective (potential (K := K) r u v) := by
  intro x y hxy
  have he (e : E) :
      extendZero r x (v e) - extendZero r y (v e) =
      extendZero r x (u e) - extendZero r y (u e) := by
    have h := congrFun hxy e
    change extendZero r x (v e) - extendZero r x (u e) =
      extendZero r y (v e) - extendZero r y (u e) at h
    calc
      extendZero r x (v e) - extendZero r y (v e) =
          (extendZero r x (v e) - extendZero r x (u e)) -
          (extendZero r y (v e) - extendZero r y (u e)) +
          (extendZero r x (u e) - extendZero r y (u e)) := by abel
      _ = _ := by rw [h, sub_self, zero_add]
  have hadj {a b : V} (h : Adj u v a b) :
      extendZero r x b - extendZero r y b =
      extendZero r x a - extendZero r y a := by
    obtain ⟨e,h|h⟩ := h
    · simpa only [h.1,h.2] using he e
    · simpa only [h.1,h.2] using (he e).symm
  have hz (a : V) : extendZero r x a - extendZero r y a = 0 := by
    have h := hconn a
    induction h with
    | refl => simp [extendZero]
    | tail _ hbc ih => exact (hadj hbc).trans ih
  funext a
  have h := hz a.val
  rw [extendZero_nonroot, extendZero_nonroot] at h
  exact sub_eq_zero.mp h

/-- The potential is injective if edgewise equality of labels forces
equality with the base label. This avoids constructing a second graph's
reachability witnesses when equality propagation is already available
on geometric occurrences or slots. Unbuilt draft. -/
theorem potential_injective_of_constant (r : V) (u v : E → V)
    (hconstant : ∀ f : V → K, (∀ e, f (u e) = f (v e)) →
      ∀ a, f a = f r) :
    Function.Injective (potential (K := K) r u v) := by
  intro x y hxy
  let f : V → K := fun a => extendZero r x a - extendZero r y a
  have he (e : E) : f (u e) = f (v e) := by
    have h := congrFun hxy e
    change extendZero r x (v e) - extendZero r x (u e) =
      extendZero r y (v e) - extendZero r y (u e) at h
    dsimp [f]
    calc
      extendZero r x (u e) - extendZero r y (u e) =
          extendZero r x (v e) - extendZero r y (v e) -
          ((extendZero r x (v e) - extendZero r x (u e)) -
           (extendZero r y (v e) - extendZero r y (u e))) := by abel
      _ = _ := by rw [h, sub_self, sub_zero]
  have hz (a : V) : f a = 0 := by
    rw [hconstant f he a]
    simp [f, extendZero_root]
  funext a
  have h := hz a.val
  change extendZero r x a.val - extendZero r y a.val = 0 at h
  rw [extendZero_nonroot, extendZero_nonroot] at h
  exact sub_eq_zero.mp h

/-- A connected primal graph and a connected boundary-circuit graph on the
same edge individuals give the desired bound once local parity is supplied.
For the application K = ZMod 2, so the label differences are parity sums. -/
theorem primal_dual_bound {B : Type*} [Fintype B] [DecidableEq B]
    (r : V) (u v : E → V) (b₀ : B) (s t : E → B)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (hdual : ∀ b, Relation.ReflTransGen (Adj s t) b₀ b)
    (hparity : ∀ x, boundary (K := K) r u v (potential (K := K) b₀ s t x) = 0) :
    Fintype.card B + Fintype.card V ≤ Fintype.card E + 2 := by
  apply boundary_count_bound r u v b₀ hconn (potential (K := K) b₀ s t)
    (potential_injective b₀ s t hdual)
  intro z hz
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hz
  exact LinearMap.mem_ker.mpr (hparity x)

end PolygonDissection.ReducedIncidence

