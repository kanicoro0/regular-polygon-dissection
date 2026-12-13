import PolygonDissection.Research.RowGraph.Blocks
import PolygonDissection.Research.RowGraph.WalkData

/-! # Putting the connected row components back together

A path cannot leave its row component. Inclusion preserves both visits
and marks. The no-gap case in the connected estimate applies before
summing, so there is no global rim connectedness hypothesis.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

open Finset

namespace Wiring
variable {I : Type*} (W : Wiring I)

variable (b : W.Block)

def pieceClass : (W.part b).cut.Class → W.cut.Class :=
  Quotient.map (W.includePort b) (fun x y e => (W.reach_iff b x y).mpr e)

theorem class_inj : Function.Injective (W.pieceClass b) := by
  intro a c
  obtain ⟨x,rfl⟩ := (W.part b).cut.cls_onto a
  obtain ⟨y,rfl⟩ := (W.part b).cut.cls_onto c
  change W.cut.cls (W.includePort b x) = W.cut.cls (W.includePort b y) → _
  intro h
  exact ((W.part b).cut.cls_eq _ _).mpr ((W.reach_iff b x y).mp ((W.cut.cls_eq _ _).mp h))

def district : W.cut.Class → W.Block :=
  Quotient.lift (fun d : I × Bool => W.block d.1) (by
    intro x y e
    exact (reach_invariant W.move W.join (fun d => W.block d.1) W.block_move W.block_join e).symm)

theorem district_piece (c) : W.district (W.pieceClass b c) = b := by
  obtain ⟨x,rfl⟩ := (W.part b).cut.cls_onto c
  exact x.1.property

def partition : (Σ i : W.Block, (W.part i).cut.Class) ≃ W.cut.Class := by
  refine Equiv.ofBijective (fun a => W.pieceClass a.1 a.2) ⟨?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    have eq := (W.district_piece i x).symm.trans ((congrArg W.district e).trans
      (W.district_piece j y))
    subst j
    exact congrArg (Sigma.mk i) (W.class_inj _ e)
  intro c
  obtain ⟨x,rfl⟩ := W.cut.cls_onto c
  exact ⟨⟨W.block x.1,(W.part _).cut.cls (⟨x.1,rfl⟩,x.2)⟩,rfl⟩

theorem restrict_iff (x) (c) :
    W.cut.cls (W.includePort b x) = W.pieceClass b c ↔ (W.part b).cut.cls x = c :=
  ⟨fun e => W.class_inj b e,fun e => congrArg (W.pieceClass b) e⟩

theorem in_part (d : I × Bool) {c} (e : W.cut.cls d = W.pieceClass b c) :
    W.block d.1 = b := (congrArg W.district e).trans (W.district_piece _ _)

private theorem transfer {X Y Z T : Type*} [Fintype X] [Fintype Y]
    {f : X → Z} {g : Y → T} {r : X → ℕ} {s : Y → ℕ} {z : Z} {t : T}
    (j : X → Y) (inj : Function.Injective j) (eq : ∀ x, g (j x) = t ↔ f x = z)
    (onto : ∀ y, g y = t → ∃ x, j x = y) (value : ∀ x, r x = s (j x)) :
    fibre f r z = fibre g s t := by
  apply sum_bij (fun a _ => j a)
  · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,(eq _).mpr (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ e => inj e
  · intro d hd
    obtain ⟨x,rfl⟩ := onto d (mem_filter.mp hd).2
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(eq _).mp (mem_filter.mp hd).2⟩,rfl⟩
  exact fun a _ => value a

variable [Fintype I]

theorem restrict_visits (c) (k) :
    ((W.part b).record c).visits k = (W.record (W.pieceClass b c)).visits k := by
  apply transfer (W.includePort b) (W.include_inj b) (fun x => W.restrict_iff b x c)
  · exact fun d eq => ⟨(⟨d.1,W.in_part b d eq⟩,d.2),rfl⟩
  intro a
  have e : W.join (W.includePort b a) = W.includePort b a ↔ (W.part b).join a = a := by
    rw [← W.include_link,(W.include_inj b).eq_iff]
  have k' : W.kind (W.includePort b a).1 = (W.part b).kind a.1 := rfl
  simp only [e,k']
  split_ifs <;> rfl

theorem restrict_marks (c) :
    ((W.part b).record c).marks = (W.record (W.pieceClass b c)).marks := by
  apply transfer Subtype.val Subtype.val_injective (fun a => W.restrict_iff b (a,true) c)
  · exact fun i eq => ⟨⟨i,W.in_part b (i,true) eq⟩,rfl⟩
  exact fun a => if_congr ((W.embedding b).mark a).symm rfl rfl

theorem record_piece (c) : W.record (W.pieceClass b c) = (W.part b).record c :=
  congrArg₂ WalkData.mk (funext fun k => (W.restrict_visits b c k).symm)
    (W.restrict_marks b c).symm

theorem tally_parts (f) : W.tally f = ∑ b, (W.part b).tally f := by
  rw [tally,← Equiv.sum_comp W.partition,Fintype.sum_sigma]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => congrArg f (W.record_piece b c)

end Wiring

end
end PolygonDissection.Research.RowGraph
