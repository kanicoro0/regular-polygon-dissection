import PolygonDissection.Research.CornerDeletion.CornerBudget
import PolygonDissection.Research.RowGraph.Matching

/-! # Edge prescriptions on a tree component

On a tree any prescribed differences are realized by a vertex
potential. Restriction gives the same property for every subset of
edges. In particular a marked edge cannot be alone in a loop or
belong to a support with no leaf.
-/
namespace PolygonDissection.Research.RowGraph
open ReducedIncidence LeafVDComponent LeafTreeSupport CornerDeletion Finset
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Finite V] [Finite E] (u v : E → V) (r : V)

/-- Rank zero is equivalent to arbitrary differences on one component.
The values on all other components can be ignored. -/
theorem tree_iff_potential (k : Type*) [Field k] :
    rank u v r = 0 ↔ ∀ w : E → k, ∃ p : V → k,
      ∀ e, Connected u v r (u e) → p (v e) - p (u e) = w e := by
  letI := Fintype.ofFinite (CV u v r)
  letI := Fintype.ofFinite (CE u v r)
  let b := base u v r
  let A := potential (K := k) b (src u v r) (dst u v r)
  have inj : Function.Injective A := potential_injective _ _ _ (connected u v r)
  have card := root_card b
  rw [rank_zero_iff]
  constructor
  · intro tree w
    have dim : Module.finrank k ({x // x ≠ b} → k) =
        Module.finrank k (CE u v r → k) := by
      rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card]
      omega
    obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
      (fun e => w e.val)
    refine ⟨Function.extend Subtype.val (extendZero b f) 0,fun e he => ?_⟩
    let z : CE u v r := ⟨e,he⟩
    change Function.extend _ _ _ (dst u v r z).val - Function.extend _ _ _ (src u v r z).val = _
    rw [Subtype.val_injective.extend_apply,Subtype.val_injective.extend_apply]
    exact congrFun hf z
  intro h
  have onto : Function.Surjective A := by
    intro w
    obtain ⟨p,hp⟩ := h (Function.extend Subtype.val w 0)
    let f (x : {x // x ≠ b}) := p x.val.val - p b.val
    have zero (x) : extendZero b f x = p x.val - p b.val := by
      by_cases t : x = b
      · rw [t,extendZero_root,sub_self]
      exact extendZero_nonroot b f ⟨x,t⟩
    refine ⟨f,?_⟩
    funext e
    change extendZero b f (dst u v r e) - extendZero b f (src u v r e) = _
    rw [zero,zero,sub_sub_sub_cancel_right]
    exact (hp _ e.property).trans (Subtype.val_injective.extend_apply _ _ e)
  have dim := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,LinearMap.ker_eq_bot.mpr inj,finrank_top,finrank_bot,
    Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at dim
  omega

/-- Deleting edges (even all the parallel copies except one) preserves
rank zero at the given root. -/
theorem subtree {J : Type*} [Finite J] (tree : rank u v r = 0)
    (g : J → E) (inj : Function.Injective g) : rank (u ∘ g) (v ∘ g) r = 0 := by
  apply (tree_iff_potential _ _ _ Bit).mpr
  intro w
  obtain ⟨p,hp⟩ := (tree_iff_potential u v r Bit).mp tree (Function.extend g w 0)
  refine ⟨p,fun e he => (hp (g e) ?_).trans (inj.extend_apply _ _ e)⟩
  apply Relation.ReflTransGen.mono _ he
  rintro a b ⟨j,d⟩
  exact ⟨g j,d⟩

/-- Any selected edge incident to the root witnesses a nonempty
subforest. It has a leaf even when the ambient tree has many more
edges at that vertex. -/
theorem subtree_leaf (tree : rank u v r = 0) (take : E → Prop)
    (hit : ∃ i, take i ∧ incident u v r i) :
    ∃ x e, Connected u v r x ∧ take e ∧ incident u v x e ∧
      ∀ i, take i → incident u v x i → i = e := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite {i // take i}
  let a : {i // take i} → V := u ∘ Subtype.val
  let b : {i // take i} → V := v ∘ Subtype.val
  have z : rank a b r = 0 := subtree u v r tree _ Subtype.val_injective
  have leaf : ∃ x ∈ component a b r, degree a b x < 2 := by
    by_contra! all
    have h := chi_nonpos_of_min_degree a b r all
    rw [chi_component,z] at h
    norm_num at h
  obtain ⟨x,hx,low⟩ := leaf
  rw [mem_component] at hx
  have has : ∃ e, incident a b x e := by
    cases hx with
    | refl =>
      obtain ⟨i,hi,t⟩ := hit
      exact ⟨⟨i,hi⟩,t⟩
    | tail _ last =>
      obtain ⟨i,h|h⟩ := last
      · exact ⟨i,.inr h.2⟩
      exact ⟨i,.inl h.1⟩
  obtain ⟨e,he⟩ := has
  have pos := degree_pos a b he
  have one : degree a b x = 1 := by omega
  refine ⟨x,e.val,?_,e.property,he,fun i hi inc => congrArg Subtype.val
    (degree_one_unique a b one (e := ⟨i,hi⟩) inc he)⟩
  exact Relation.ReflTransGen.mono (fun _ _ ⟨i,t⟩ => ⟨i.val,t⟩) hx

/-- The unit prescription at one edge gives a cut with exactly that
edge across it. It stays inside the chosen tree. -/
theorem single_cut [Fintype V] (e : E) (tree : rank u v (u e) = 0) :
    ∃ S ⊆ component u v (u e), u e ∈ S ∧ v e ∉ S ∧ ∀ i, i ≠ e → (u i ∈ S ↔ v i ∈ S) := by
  obtain ⟨p,hp⟩ := (tree_iff_potential u v (u e) Bit).mp tree
    (fun i => if i = e then 1 else 0)
  let S := (component u v (u e)).filter fun x => p x = p (u e)
  refine ⟨S,filter_subset ..,mem_filter.mpr ⟨(mem_component ..).mpr .refl,rfl⟩,?_,?_⟩
  · intro h
    have a := hp e .refl
    rw [if_pos rfl,(mem_filter.mp h).2,sub_self] at a
    exact zero_ne_one a
  intro i ne
  simp only [S,mem_filter,mem_component,← edge_connected_iff]
  apply and_congr_right
  intro h
  rw [sub_eq_zero.mp ((hp i h).trans (if_neg ne))]

end
end PolygonDissection.Research.RowGraph
