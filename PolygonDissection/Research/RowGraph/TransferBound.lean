import PolygonDissection.Research.RowGraph.BoundaryPairs

/-! # A capacity bound for an arbitrary set of mixed vertex trees -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
local notation "W" => D.wiring one_pos

/-- Two mixed paths per tree, two ends per eligible interval. At
equality every eligible interval crosses and both ends are in these
trees. No assumption on the permutation within a tree is needed. -/
theorem transfer_bound (T : Finset D.Cluster)
    (trees : ∀ C ∈ T, D.disk C ∧ 0 < D.r C ∧ 0 < D.sCount C)
    (S : Finset (Loose D.t)) (eligible : ∀ i j, D.paired (.inl i) = .inr j → i ∈ S) :
    T.card ≤ S.card ∧ (T.card = S.card → ∀ i ∈ S,
      (∃ j, D.paired (.inl i) = .inr j) ∧ ∀ b, D.hue (.inl i) b ∈ T) := by
  let V := S ×ˢ (univ : Finset Bool)
  let paint (x : Loose D.t × Bool) := D.hue (.inl x.1) x.2
  let U := V.filter fun x => ∃ j, D.paired (.inl x.1) = .inr j
  have low : T.card * 2 ≤ (U.filter (fun x => paint x ∈ T)).card := by
    have e : (U.filter (fun x => paint x ∈ T)).card = ∑ j ∈ T, #{i ∈ U | paint i = j} := by
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      ext; simp
    rw [e,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro C m
    obtain ⟨tr,r,s⟩ := trees C m
    have bound := D.tree_two_crossings one_pos tr r s
    rw [crossing,atCluster,fibre] at bound
    simp only [WalkData.crosses,sum_boole,Nat.cast_id] at bound
    refine bound.trans (card_le_card_of_surjOn
      (fun x : Loose D.t × Bool => (W).cut.cls (.inl x.1,x.2)) ?_)
    intro c h
    simp only [mem_coe,mem_filter] at h
    obtain ⟨⟨_,hc⟩,a⟩ := h
    obtain ⟨i,j,b,p,g⟩ := D.cross_port a
    have t : paint (i,b) = C := (congrArg (D.tag one_pos) g).trans hc
    exact ⟨(i,b),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨eligible _ _ p,mem_univ _⟩,j,p⟩,t⟩,g⟩
  have card : V.card = S.card * 2 := by simp [V]
  have sub : U.filter (fun x => paint x ∈ T) ⊆ V := (filter_subset ..).trans (filter_subset ..)
  have high := card_le_card sub
  refine ⟨by omega,fun e i m => ?_⟩
  have full := eq_of_subset_of_card_le sub (by omega)
  have hit (b : Bool) := mem_filter.mp
    (full.symm ▸ (mem_product.mpr ⟨m,mem_univ b⟩ : (i,b) ∈ V) :
      (i,b) ∈ U.filter (fun x => paint x ∈ T))
  exact ⟨(mem_filter.mp (hit false).1).2,fun b => (hit b).2⟩

/-- A threshold above every interval on the second host.
The eligible intervals are on the first host. -/
def shortIntervals (M : ℝ) := univ.filter fun i => span D.t i ≤ M

theorem eligible {M : ℝ} (size : ∀ j, span D.s j ≤ M)
    (i j) (p : D.paired (.inl i) = .inr j) : i ∈ D.shortIntervals M := by
  have e := D.paired_span (.inl i)
  rw [p,D.span₁,D.span₂] at e
  exact mem_filter.mpr ⟨mem_univ _,e ▸ size j⟩

/-- The longer intervals occur in pairs entirely within one host. -/
theorem long_even {M : ℝ} (size : ∀ j, span D.s j ≤ M) :
    2 ∣ (D.shortIntervals M)ᶜ.card := by
  let T := (D.shortIntervals M)ᶜ
  have m (i : ↥T) : ∃ j : ↥T, D.paired (.inl i.val) = .inl j.val := by
    cases p : D.paired (.inl i.val) with
    | inr j => exact ((mem_compl.mp i.property) (D.eligible size _ _ p)).elim
    | inl j =>
      have e := D.paired_span (.inl i.val)
      rw [p,D.span₁,D.span₁] at e
      have u : j ∈ T := mem_compl.mpr (by
        intro m
        apply mem_compl.mp i.property
        exact mem_filter.mpr ⟨mem_univ _,e ▸ (mem_filter.mp m).2⟩)
      exact ⟨⟨j,u⟩,rfl⟩
  choose f h using m
  have inv : Function.Involutive f := fun i =>
    Subtype.ext (Sum.inl.inj ((h (f i)).symm.trans (D.paired_symm (h i))))
  obtain ⟨E,fin,g,_⟩ := enumerate f inv (fun i eq => D.paired_ne _
    ((h i).trans (congrArg (fun j : ↥T => (Sum.inl j.val : D.Intervals)) eq)))
  letI := Fintype.ofFinite E
  refine ⟨Fintype.card E,?_⟩
  have k := Fintype.card_congr g
  change Fintype.card (E × Bool) = Fintype.card ↥T at k
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,mul_comm] at k
  exact k.symm

/-- When every side has been cut once and the opposite intervals
are shorter than half a side, at most the largest even number below
or equal to the number of sides can cross. -/
theorem short_bound {M L : ℝ} (size : ∀ j, span D.s j ≤ M) (large : 2 * M < L)
    (a : Equilateral H L) (sat : (splitSides D.t D.ht).card = (Tiling.marks D.t).card)
    (all : ∀ s, s ∈ splitSides D.t D.ht) :
    (D.shortIntervals M).card ≤ 2 * (Fintype.card (Side D.t) / 2) := by
  let A := D.shortIntervals M
  have long (s) : ∃ b, nearEnd D.t D.ht s b ∈ Aᶜ := by
    by_contra! no
    simp only [mem_compl,not_not,A,shortIntervals,mem_filter] at no
    linarith only [(no false).2,(no (!false)).2,D.left.span_pair _ _ sat a (all s) false,large]
  choose b hb using long
  have m := card_le_card_of_injOn (s := (univ : Finset (Side D.t))) (t := Aᶜ)
    (fun x => nearEnd D.t D.ht x (b x)) (fun x _ => hb x)
    (fun _ _ _ _ e => D.left.near_unique _ _ e)
  have e := Fintype.card_le_of_surjective (fun p : Side D.t × Bool => nearEnd D.t D.ht p.1 p.2)
    (fun i => by obtain ⟨s,j,h⟩ := D.left.every_interval _ _ sat i; exact ⟨(s,j),h⟩)
  rw [card_univ] at m
  rw [Fintype.card_prod,Fintype.card_bool] at e
  have h := card_add_card_compl A
  have even : 2 ∣ Aᶜ.card := D.long_even size
  change A.card ≤ _
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
