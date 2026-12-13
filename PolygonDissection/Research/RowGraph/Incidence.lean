import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.LocallyConstant.Basic

/-! # Constant incidence on a connected stratum of a closed family

Near any point, indices in a locally finite closed family can only
disappear. If proper containment of two incidence sets is impossible,
the sets of indices are constant on each connected stratum. The
two-sheet case identifies entire closed cells from their open parts.
-/
namespace PolygonDissection.Research.RowGraph.Incidence
open Set Filter
open scoped Classical Topology
variable {D X : Type*} [TopologicalSpace X] {C : D → Set X} {S V : Set X}

theorem near (lf : LocallyFinite C) (cl : ∀ i, IsClosed (C i)) (x : X) :
    ∀ᶠ y in nhds x, ∀ i, y ∈ C i → x ∈ C i :=
  Eventually.mono (lf.iInter_compl_mem_nhds cl x) fun _ h i hy =>
    by_contra fun no => mem_iInter₂.mp h i no hy

theorem constant (lf : LocallyFinite C) (cl : ∀ i, IsClosed (C i))
    (conn : IsPreconnected S)
    (anti : ∀ x ∈ S, ∀ y ∈ S, (∀ i, y ∈ C i → x ∈ C i) → ∀ i, x ∈ C i → y ∈ C i)
    {x y : X} (m : x ∈ S) (n : y ∈ S) (i : D) (h : x ∈ C i) : y ∈ C i := by
  let f (p : S) := {j | p.val ∈ C j}
  letI := isPreconnected_iff_preconnectedSpace.mp conn
  have t : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro p
    obtain ⟨U,sub,op,g⟩ := mem_nhds_iff.mp (near lf cl p.val)
    refine ⟨Subtype.val ⁻¹' U,op.preimage continuous_subtype_val,g,?_⟩
    intro q k
    exact Set.ext fun j => ⟨sub k j,anti _ p.property _ q.property (sub k) j⟩
  exact (Set.ext_iff.mp (t.apply_eq_of_preconnectedSpace ⟨x,m⟩ ⟨y,n⟩) i).mp h

theorem twins {L : Type*} (V : Set X) (C : D → Set X) (owner : D → L)
    (lf : LocallyFinite C) (conn : ∀ i, IsPreconnected (C i \ V))
    (non : ∀ i, (C i \ V).Nonempty) (reg : ∀ i, closure (C i \ V) = C i)
    (pair : ∀ i, ∀ x ∈ C i \ V, ∃ j, owner j ≠ owner i ∧ x ∈ C j ∧ ∀ k, x ∈ C k → k = i ∨ k = j) :
    ∃ t : D → D, Function.Involutive t ∧ ∀ i, t i ≠ i ∧ C (t i) = C i ∧ owner (t i) ≠ owner i := by
  have cl (i) : IsClosed (C i) := (reg i) ▸ isClosed_closure
  have grow (i j) (x) (m : x ∈ C i \ V) (e : x ∈ C j) : C i ⊆ C j := by
    rw [← reg i]
    apply closure_minimal _ (cl j)
    refine fun y n => constant lf cl (conn i) ?_ m n j e
    intro u a v b small k ku
    obtain ⟨s,_,_,only⟩ := pair i u a
    obtain ⟨t,d,g,_⟩ := pair i v b
    have h := (only t (small t g)).resolve_left fun z => d (congrArg owner z)
    rcases only k ku with rfl|rfl
    · exact b.1
    rwa [← h]
  choose x h using non
  choose t d belongs only using fun i => pair i (x i) (h i)
  have eq (i) : C (t i) = C i :=
    (grow (t i) i _ ⟨belongs i,(h i).2⟩ (h i).1).antisymm
      (grow i (t i) _ (h i) (belongs i))
  refine ⟨t,fun i => ?_,fun i => ⟨fun e => d i (congrArg owner e),eq i,d i⟩⟩
  exact ((only (t i) i (by rw [← eq i]; exact (h (t i)).1)).resolve_left
    fun h => d i (congrArg owner h.symm)).symm

end PolygonDissection.Research.RowGraph.Incidence
