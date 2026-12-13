import PolygonDissection.Research.CornerDeletion.Deletion

/-! # Finite functional graphs with a sink and their subtree sums

Only the source map is required to be injective. Nothing is assumed
about components not meeting a sink. We keep the oriented occurrences,
including the two half edges of any subdivided arrow.
-/
namespace PolygonDissection.Research.RowGraph.Rooted
open LeafVDComponent LeafComponentBalance CornerDeletion Finset
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} (s t : E → V)

/-- Each arc points from its source to its target. -/
def Arc (x y : V) := ∃ e, s e = x ∧ t e = y

abbrev To (x y : V) := Relation.ReflTransGen (Arc s t) x y
def Sink (x : V) := ∀ e, s e ≠ x

variable {s t} {r x y z : V}

theorem step (e : E) : Arc s t (s e) (t e) := ⟨e,rfl,rfl⟩

theorem To.weak (h : To s t x y) : Connected s t x y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,u,v⟩ := h
    exact ih.tail ⟨e,.inl ⟨u,v⟩⟩

theorem Sink.stop (h : Sink s r) (p : To s t r y) : r = y := by
  rcases p.cases_head with e|⟨z,⟨a,u,_⟩,_⟩
  · exact e
  exact (h a u).elim

variable (inj : Function.Injective s)
include inj

theorem towards (e : E) (h : s e ≠ x) : To s t (s e) x ↔ To s t (t e) x := by
  refine ⟨fun p => ?_,fun p => p.head (step _)⟩
  rcases p.cases_head with eq|⟨z,⟨f,u,v⟩,q⟩
  · exact (h eq).elim
  obtain rfl := inj u
  rwa [v]

theorem sink_reached (hr : Sink s r) (p : Connected s t r x) : To s t x r := by
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
    · exact (towards inj _ (hr e)).mp ih
    exact ih.head (step _)

theorem sink_unique (hr : Sink s r) (hx : Sink s x) (p : Connected s t r x) : x = r :=
  hx.stop (sink_reached inj hr p)

theorem no_return (hr : Sink s r) {e : E} (p : Connected s t r (s e)) :
    ¬ To s t (t e) (s e) := by
  intro ret
  have same (f : E) : To s t (s f) (s e) ↔ To s t (t f) (s e) := by
    by_cases h : f = e
    · subst f
      exact iff_of_true .refl ret
    exact towards inj f (inj.ne h)
  have stable {x y} (a : Connected s t x y) : To s t x (s e) ↔ To s t y (s e) := by
    induction a with
    | refl => rfl
    | tail _ g ih =>
      obtain ⟨f,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := g
      · exact ih.trans (same f)
      exact ih.trans (same f).symm
  exact hr e (hr.stop ((stable p).mpr .refl)).symm

variable [Fintype V]

/-- All vertices upstream of x, including x. -/
def below (s t : E → V) (x : V) := univ.filter (fun y => To s t y x)

omit inj in
@[simp] theorem mem_below : y ∈ below s t x ↔ To s t y x := by simp [below]

variable [Fintype E]

theorem tree (hr : Sink s r) : rank s t r = 0 := by
  have h := chi_component s t r
  have less : (univ.filter (fun e => s e ∈ component s t r)).card < (component s t r).card := by
    rw [← card_image_of_injective _ inj]
    apply Finset.card_lt_card
    refine ⟨?_,fun sub => ?_⟩
    · intro x hx
      obtain ⟨e,h,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp h).2
    obtain ⟨e,_,eq⟩ := mem_image.mp (sub ((mem_component ..).mpr .refl))
    exact hr e eq
  unfold chi at h
  omega

omit inj [Fintype V] in
theorem demand_on (s t : E → V) (f : E → ℝ) (B : Finset V) :
    ∑ x ∈ B, demand s t f x =
      ∑ e, ((if s e ∈ B then f e else 0) - (if t e ∈ B then f e else 0)) := by
  unfold demand
  rw [sum_comm]
  exact sum_congr rfl (fun e _ => by rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq])

omit inj in
theorem demand_zero (s t : E → V) (f : E → ℝ) (r : V) :
    ∑ x ∈ component s t r, demand s t f x = 0 := by
  rw [demand_on]
  apply sum_eq_zero
  intro e _
  simp only [mem_component,edge_connected_iff s t r e,sub_self]

theorem subtree_sum (hr : Sink s r) {e : E} (p : Connected s t r (s e))
    (f : E → ℝ) : ∑ x ∈ below s t (s e), demand s t f x = f e := by
  rw [demand_on,sum_eq_single_of_mem e (mem_univ _)]
  · rw [if_pos (mem_below.mpr .refl),if_neg (mt mem_below.mp (no_return inj hr p)),sub_zero]
  intro g _ h
  simp only [mem_below,towards (t := t) inj g (inj.ne h),sub_self]

/-- The weights point toward the sink. Supply at a vertex is the mass
injected from outside the graph. -/
def Flow (s t : E → V) (cut : V → ℝ) (f : E → ℝ) :=
  ∀ x, ¬ Sink s x → demand s t f x = cut x

variable {cut : V → ℝ} {f : E → ℝ} (flow : Flow s t cut f)
include flow

omit inj in
theorem has_sink (x : V) (hit : 0 < ∑ y ∈ component s t x, cut y) :
    ∃ r, Connected s t x r ∧ Sink s r := by
  by_contra! h
  have eq := sum_congr (s₁ := component s t x) rfl (fun y hy =>
    flow y (h y ((mem_component ..).mp hy)))
  rw [demand_zero] at eq
  exact hit.ne eq

theorem forced (hr : Sink s r) {e : E} (p : Connected s t r (s e)) :
    f e = ∑ x ∈ below s t (s e), cut x := by
  rw [← subtree_sum inj hr p f]
  apply sum_congr rfl
  intro x hx
  exact flow x fun no => no e (no.stop (mem_below.mp hx)).symm

theorem total (hr : Sink s r) :
    ∑ x ∈ component s t r, cut x = cut r - demand s t f r := by
  have z := demand_zero s t f r
  have self := (mem_component s t r r).mpr .refl
  have eq := sum_eq_single_of_mem (f := fun x => cut x - demand s t f x) r self
    (fun x hx h => sub_eq_zero.mpr (flow x fun bad =>
      h (sink_unique inj hr bad ((mem_component ..).mp hx))).symm)
  rwa [sum_sub_distrib,z,sub_zero] at eq

omit flow inj in
theorem exists_flow (r : V) (conn : ∀ y, Connected s t r y) (hr : Sink s r) (cut : V → ℝ) :
    ∃ f, Flow s t cut f := by
  obtain ⟨f,hf⟩ := ReducedIncidence.surjective_boundary r s t conn
    (fun y => -cut y.val)
  refine ⟨f,fun x live => ?_⟩
  have ne : x ≠ r := fun e => live (e.symm ▸ hr)
  let z : {x // x ≠ r} := ⟨x,ne⟩
  have eq := congrFun hf z
  rw [ReducedIncidence.boundary_apply] at eq
  have twist : - demand s t f x = -cut x := by
    rw [← show _ = -cut x from eq]
    unfold demand
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    change _ = f e * ((if t e = x then 1 else 0) - (if s e = x then 1 else 0))
    split_ifs <;> ring
  exact neg_inj.mp twist

omit flow in
/-- Exact feasibility test for a specified orientation and specified
injections on a connected graph with a sink. The solution is unique. -/
theorem feasible (r : V) (conn : ∀ y, Connected s t r y) (hr : Sink s r) (cut : V → ℝ) :
    (∃! f : E → ℝ, Flow s t cut f ∧ ∀ e, f e ∈ Set.Ioo (0:ℝ) 1) ↔
      ∀ e, (∑ x ∈ below s t (s e), cut x) ∈ Set.Ioo (0:ℝ) 1 := by
  constructor
  · rintro ⟨f,⟨h,w⟩,_⟩ e
    rw [← forced inj h hr (conn (s e))]
    exact w e
  intro h
  obtain ⟨f,hf⟩ := exists_flow r conn hr cut
  refine ⟨f,⟨hf,fun e => ?_⟩,fun g hg => ?_⟩
  · rw [forced inj hf hr (conn (s e))]
    exact h e
  funext e
  rw [forced inj hg.1 hr (conn (s e)),forced inj hf hr (conn (s e))]

end
end PolygonDissection.Research.RowGraph.Rooted
