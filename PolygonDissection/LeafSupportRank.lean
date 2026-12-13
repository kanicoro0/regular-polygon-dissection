import PolygonDissection.LeafTreeSupport

/-! The ambient tree's reduced incidence injectivity descends to
every nonempty edge support. Choose the deleted ambient root inside
the support, so no full-boundary or cycle reconstruction is needed. -/
namespace PolygonDissection.LeafSupportRank
open scoped BigOperators
open ReducedIncidence
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (u v : E → V) (S : Finset E)

def vertices : Finset V := S.image u ∪ S.image v

abbrev SE := {e : E // e ∈ S}
abbrev SV := {x : V // x ∈ vertices u v S}

def src (e : SE S) : SV u v S :=
  ⟨u e.val,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩)⟩

def dst (e : SE S) : SV u v S :=
  ⟨v e.val,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩)⟩

def extend (x : SE S → ℚ) (e : E) : ℚ :=
  if he : e ∈ S then x ⟨e,he⟩ else 0

theorem extend_injective : Function.Injective (extend S) := by
  intro x y h
  funext e
  have he := congrFun h e.val
  simpa [extend,e.property] using he

theorem incident_support (z : SV u v S) :
    ∃ e : SE S, LeafTreeSupport.incident (src u v S) (dst u v S) z e := by
  rcases Finset.mem_union.mp z.property with h | h
  · obtain ⟨e,he,hz⟩ := Finset.mem_image.mp h
    exact ⟨⟨e,he⟩,Or.inl (Subtype.ext hz)⟩
  · obtain ⟨e,he,hz⟩ := Finset.mem_image.mp h
    exact ⟨⟨e,he⟩,Or.inr (Subtype.ext hz)⟩

theorem boundary_extend_inside (r : SV u v S)
    (x : SE S → ℚ) (z : {z : SV u v S // z ≠ r}) :
    boundary (K := ℚ) r.val u v (extend S x)
      ⟨z.val.val,fun h => z.property (Subtype.ext h)⟩ =
    boundary (K := ℚ) r (src u v S) (dst u v S) x z := by
  rw [boundary_apply,boundary_apply]
  calc
    _ = ∑ e ∈ S, extend S x e *
        ((if v e = z.val.val then 1 else 0) -
         (if u e = z.val.val then 1 else 0)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro e _ he
      simp [extend,he]
    _ = _ := by
      rw [← Finset.sum_attach]
      have hattach : S.attach = (Finset.univ : Finset (SE S)) :=
        Finset.eq_univ_of_forall (fun e => Finset.mem_attach S e)
      rw [hattach]
      apply Finset.sum_congr rfl
      intro e _
      simp [extend,e.property,src,dst,Subtype.ext_iff]

theorem boundary_extend_outside (r : SV u v S)
    (x : SE S → ℚ) (z : {z : V // z ≠ r.val})
    (hz : z.val ∉ vertices u v S) :
    boundary (K := ℚ) r.val u v (extend S x) z = 0 := by
  rw [boundary_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e ∈ S
  · have hu : u e ≠ z.val := by
      intro h
      apply hz
      rw [← h]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    have hv : v e ≠ z.val := by
      intro h
      apply hz
      rw [← h]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    simp [hu,hv]
  · simp [extend,he]

theorem support_boundary_injective (r : SV u v S)
    (hinj : Function.Injective (boundary (K := ℚ) r.val u v)) :
    Function.Injective (boundary (K := ℚ) r (src u v S) (dst u v S)) := by
  intro x y hxy
  apply extend_injective S
  apply hinj
  funext z
  by_cases hz : z.val ∈ vertices u v S
  · let z' : {z : SV u v S // z ≠ r} :=
      ⟨⟨z.val,hz⟩,fun h => z.property (congrArg Subtype.val h)⟩
    exact (boundary_extend_inside u v S r x z').trans
      ((congrFun hxy z').trans (boundary_extend_inside u v S r y z').symm)
  · rw [boundary_extend_outside u v S r x z hz,
      boundary_extend_outside u v S r y z hz]

theorem support_count (r : SV u v S)
    (hinj : Function.Injective (boundary (K := ℚ) r.val u v)) :
    Fintype.card (SE S) + 1 ≤ Fintype.card (SV u v S) := by
  let B := boundary (K := ℚ) r (src u v S) (dst u v S)
  have hb : Function.Injective B := support_boundary_injective u v S r hinj
  have h := B.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hb,finrank_bot,add_zero,
    Module.finrank_fintype_fun_eq_card] at h
  have hl := Submodule.finrank_mono
    (show LinearMap.range B ≤ ⊤ from le_top)
  rw [h,finrank_top,Module.finrank_fintype_fun_eq_card] at hl
  have hc := root_card r
  omega

/-- A connected component of rank zero has injective reduced
incidence for every root. The only count is |E|+1=|V|. -/
theorem ambient_tree_injective (r : V)
    (hconn : ∀ x, Relation.ReflTransGen (Adj u v) r x)
    (htree : Fintype.card E + 1 = Fintype.card V) :
    Function.Injective (boundary (K := ℚ) r u v) := by
  have h := kernel_dimension (K := ℚ) r u v hconn
  have hc := root_card r
  have hz : Module.finrank ℚ (LinearMap.ker (boundary (K := ℚ) r u v)) = 0 := by
    omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

theorem support_two_degree_one (r : SV u v S)
    (hconn : ∀ x, Relation.ReflTransGen (Adj u v) r.val x)
    (htree : Fintype.card E + 1 = Fintype.card V) :
    ∃ x y : SV u v S, x ≠ y ∧
      LeafTreeSupport.degree (src u v S) (dst u v S) x = 1 ∧
      LeafTreeSupport.degree (src u v S) (dst u v S) y = 1 := by
  exact LeafTreeSupport.two_degree_one (src u v S) (dst u v S)
    (Fintype.card_pos_iff.mpr ⟨r⟩)
    (support_count u v S r (ambient_tree_injective u v r.val hconn htree))
    (incident_support u v S)

end
end PolygonDissection.LeafSupportRank
