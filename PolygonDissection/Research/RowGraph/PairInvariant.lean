import PolygonDissection.Research.RowGraph.PairPeriod

/-! # A two-state invariant at the ends of an alternating path -/
namespace PolygonDissection.Research.RowGraph
open LeafPairTransport Function
open scoped Classical
noncomputable section

/-- The second involution need only respect the invariant away
from its fixed points. Those are precisely the ends at which the
comparison changes the state. -/
theorem PairPeriod.transport {X Y : Type*} {C I : X → X}
    (c : Function.Involutive C) (i : Function.Involutive I)
    (R : Y → Y → Prop) (refl : Reflexive R) (tr : Transitive R)
    (v : X → Bool → Y) (hc : ∀ d b, R (v d b) (v (C d) (!b)))
    (hi : ∀ d b, I d ≠ d → R (v d b) (v (I d) (!b)))
    {a z : Leaf I} (ne : z ≠ a) (path : Reach C I a.val z.val) (b : Bool) : R (v a.val b) (v z.val (!b)) := by
  obtain ⟨m,pos,per,e⟩ := PairPeriod.half C I c i _ _ ne path
  have across (n : ℕ) (hn : n < m) : R (v a.val b) (v ((I ∘ C)^[n] a.val) b) := by
    induction n with
    | zero => exact refl _
    | succ n ih =>
      have moving : I ((I ∘ C)^[n+1] a.val) ≠ (I ∘ C)^[n+1] a.val := by
        intro h
        have p := (PairPeriod.fixed C I c i a (n+1)).mp h
        have := p.minimalPeriod_le (by omega)
        omega
      rw [iterate_succ_apply',comp_apply] at moving ⊢
      have h := tr (ih (by omega)) (hc _ b)
      simpa only [Bool.not_not] using tr h (hi _ (!b) (mt (congrArg I) moving))
  obtain _|n := m
  · contradiction
  rw [iterate_succ_apply',comp_apply] at e
  rw [← i.injective (e.trans z.property.symm)]
  exact tr (across n (by omega)) (hc _ _)

/-- Reading the actual partner is one application to the two leaves. -/
theorem partner_invariant {X Y : Type*} {C I : X → X}
    (c : Function.Involutive C) (i : Function.Involutive I)
    (two : UniqueOther C I) (R : Y → Y → Prop) (refl : Reflexive R) (tr : Transitive R)
    (v : X → Bool → Y) (hc : ∀ d b, R (v d b) (v (C d) (!b)))
    (hi : ∀ d b, I d ≠ d → R (v d b) (v (I d) (!b)))
    (a : Leaf I) (b : Bool) : R (v a.val b) (v (partner C I two a).val (!b)) := by
  obtain ⟨ne,path⟩ := partner_spec C I two a
  exact PairPeriod.transport c i R refl tr v hc hi ne path b

end
end PolygonDissection.Research.RowGraph
