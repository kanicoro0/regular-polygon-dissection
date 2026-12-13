import PolygonDissection.Research.RowGraph.Wiring

/-! # Restriction to complete rows and disjoint union of shores -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

variable {I : Type*}

variable {J : Type*} {σ : Perm I} {τ : Perm J} {f : I → J}

theorem send_cycle [Finite I] (step : ∀ x, f (σ x) = τ (f x))
    {x y : I} (s : σ.SameCycle x y) : τ.SameCycle (f x) (f y) :=
  along_cycle s (P := fun z => τ.SameCycle (f x) (f z)) .rfl
    (fun i _ h => by dsimp only; rw [step]; exact sameCycle_apply_right.mpr h)

theorem lift_cycle [Finite J] (step : ∀ x, f (σ x) = τ (f x))
    {x : I} {y : J} (s : τ.SameCycle (f x) y) : ∃ z, σ.SameCycle x z ∧ f z = y := by
  apply along_cycle s (P := fun j => ∃ z, σ.SameCycle x z ∧ f z = j) ⟨x,.rfl,rfl⟩
  rintro _ _ ⟨z,sz,rfl⟩
  exact ⟨σ z,sameCycle_apply_right.mpr sz,step _⟩

namespace Track
variable {T : Track I} {U : Track J} {α : ℝ}

/-- Inclusion of entire rows preserving measured coordinates. -/
structure Embeds (T : Track I) (U : Track J) (f : I → J) : Prop where
  inj : Function.Injective f
  step : ∀ i, f (T.next i) = U.next (f i)
  left : ∀ i, U.l (f i) = T.l i
  right : ∀ i, U.r (f i) = T.r i
  kind : ∀ i, U.kind (f i) = T.kind i

/-- The hypotheses of Ordered at a single basepoint. -/
def AtRow (T : Track I) (α : ℝ) (i : I) : Prop :=
  T.l i ≠ T.r i ∧ T.kind (T.next i) = T.kind i ∧
  (T.gap i → T.r i - T.l (T.next i) = if T.kind i then α else 1) ∧
  (T.gap i → ∀ j, T.next.SameCycle i j → T.neg j = 0 ∧ (T.gap j → j = i)) ∧
  ((∀ j, T.next.SameCycle i j → ¬T.gap j) →
    ∃ a b, T.next.SameCycle i a ∧ T.next.SameCycle i b ∧ a ≠ b ∧
      (∀ j, T.next.SameCycle i j → (T.neg j ≠ T.neg (T.next j) ↔ j = a ∨ j = b)) ∧
      ∃ j, T.next.SameCycle i j ∧ T.mark j)

theorem ordered_iff : T.Ordered α ↔ ∀ i, T.AtRow α i := by
  exact ⟨fun h i => ⟨h.size i,h.shore i,h.reset i,h.rim i,h.folds i⟩,
    fun h => ⟨fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1,
      fun i => (h i).2.2.2.1,fun i => (h i).2.2.2.2⟩⟩

namespace Embeds
variable (e : Embeds T U f)
include e

theorem len (i) : U.len (f i) = T.len i := by rw [Track.len,e.left,e.right]; rfl
theorem gap (i) : U.gap (f i) ↔ T.gap i := by rw [Track.gap,← e.step,e.left,e.right]; rfl
theorem neg (i) : U.neg (f i) = T.neg i := by rw [Track.neg,e.right,e.left]; rfl
theorem mark (i) : U.mark (f i) ↔ T.mark i := by
  rw [Track.mark,← e.step,e.neg,e.neg,e.gap]; rfl

variable [Finite I] [Finite J]

theorem cycle (i j) : U.next.SameCycle (f i) (f j) ↔ T.next.SameCycle i j := by
  refine ⟨fun h => ?_,send_cycle e.step⟩
  obtain ⟨k,hk,eq⟩ := lift_cycle e.step h
  exact e.inj eq ▸ hk

theorem all {i : I} (P : J → Prop) :
    (∀ y, U.next.SameCycle (f i) y → P y) ↔ (∀ x, T.next.SameCycle i x → P (f x)) := by
  refine ⟨fun h x hx => h _ ((e.cycle _ _).mpr hx),fun h y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := lift_cycle e.step hy
  exact h x hx

theorem some {i : I} (P : J → Prop) :
    (∃ y, U.next.SameCycle (f i) y ∧ P y) ↔ (∃ x, T.next.SameCycle i x ∧ P (f x)) := by
  refine ⟨?_,fun ⟨x,hx,h⟩ => ⟨_,(e.cycle _ _).mpr hx,h⟩⟩
  rintro ⟨y,hy,h⟩
  obtain ⟨x,hx,rfl⟩ := lift_cycle e.step hy
  exact ⟨_,hx,h⟩

theorem local_order (i : I) : U.AtRow α (f i) ↔ T.AtRow α i := by
  simp only [AtRow,← e.step,e.kind,e.left,e.right,e.gap]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr ?_ ?_
  · rw [e.all]
    simp only [e.neg,e.gap,e.inj.eq_iff]
  rw [e.all]
  simp only [e.gap]
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨a,b,sa,sb,ne,flip,m⟩
    obtain ⟨x,hx,rfl⟩ := lift_cycle e.step sa
    obtain ⟨y,hy,rfl⟩ := lift_cycle e.step sb
    rw [e.all] at flip
    rw [e.some] at m
    simp only [← e.step,e.neg,e.inj.eq_iff] at flip
    simp only [e.mark] at m
    exact ⟨x,y,hx,hy,fun c => ne (congrArg f c),flip,m⟩
  rintro ⟨x,y,hx,hy,ne,flip,m⟩
  refine ⟨f x,f y,send_cycle e.step hx,send_cycle e.step hy,e.inj.ne ne,?_,?_⟩
  · rw [e.all]
    simpa only [← e.step,e.neg,e.inj.eq_iff] using flip
  rw [e.some]
  simpa only [e.mark] using m

theorem ordered (h : U.Ordered α) : T.Ordered α :=
  ordered_iff.mpr (fun i => (e.local_order i).mp (ordered_iff.mp h _))

end Embeds

def sum (T : Track I) (U : Track J) : Track (I ⊕ J) where
  next := Equiv.sumCongr T.next U.next
  l := Sum.elim T.l U.l
  r := Sum.elim T.r U.r
  kind := Sum.elim T.kind U.kind

theorem inl (T : Track I) (U : Track J) : Embeds T (T.sum U) Sum.inl :=
  ⟨Sum.inl_injective,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem inr (T : Track I) (U : Track J) : Embeds U (T.sum U) Sum.inr :=
  ⟨Sum.inr_injective,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem ordered_sum [Finite I] [Finite J] (t : T.Ordered α) (u : U.Ordered α) :
    (T.sum U).Ordered α := by
  apply ordered_iff.mpr
  rintro (i|j)
  · exact ((T.inl U).local_order i).mpr (ordered_iff.mp t _)
  exact ((T.inr U).local_order j).mpr (ordered_iff.mp u _)

end Track

end
end PolygonDissection.Research.RowGraph
