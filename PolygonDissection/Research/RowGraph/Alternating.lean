import PolygonDissection.Research.RowGraph.Banks
import PolygonDissection.Research.RowGraph.Matching
import PolygonDissection.Research.RowGraph.PairPeriod

/-! # Orienting alternating circuits, also with reflections

Each of two perfect matchings reverses a common Boolean colouring.
An orientation belongs to a circuit. There is no preferred direction
on a transported interval or on the ambient polygon.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


variable {X : Type*}

/-- A finite system of transported ports and local links.
At cuts the local link fixes the port. The across-row matching
of these ports is provided separately by `bridge`. -/
structure Cut (X : Type*) where
  move : X → X
  link : X → X
  move_inv : Function.Involutive move
  link_inv : Function.Involutive link
  move_free : ∀ x, move x ≠ x
  bridge : Leaf link → Leaf link
  bridge_inv : Function.Involutive bridge
  bridge_free : ∀ x, bridge x ≠ x

namespace Cut
variable (D : Cut X)

def related : Setoid X where
  r := Reach D.move D.link
  iseqv := ⟨fun _ => .refl,fun h => reach_symmetric _ _ D.move_inv D.link_inv h,
    fun h k => Relation.ReflTransGen.trans h k⟩

abbrev Class := Quotient D.related
def cls : X → D.Class := Quotient.mk _

theorem cls_eq (x y : X) :
    D.cls x = D.cls y ↔ Reach D.move D.link x y := Quotient.eq

theorem cls_onto : Function.Surjective D.cls := Quotient.mk_surjective

@[simp] theorem cls_move (x) : D.cls (D.move x) = D.cls x :=
  Eq.symm ((D.cls_eq _ _).mpr (.single (.inl rfl)))
@[simp] theorem cls_link (x) : D.cls (D.link x) = D.cls x :=
  Eq.symm ((D.cls_eq _ _).mpr (.single (.inr rfl)))

variable [Finite X]

theorem two : UniqueOther D.move D.link :=
  PairPeriod.finite _ _ D.move_inv D.link_inv D.move_free

def other := partner D.move D.link D.two

theorem other_inv : Function.Involutive D.other :=
  partner_involutive _ _ D.move_inv D.link_inv D.two

theorem other_ne (x : Leaf D.link) : D.other x ≠ x := (partner_spec _ _ D.two x).1

theorem cls_other (x : Leaf D.link) : D.cls (D.other x).val = D.cls x.val :=
  ((D.cls_eq _ _).mpr (partner_spec _ _ D.two x).2).symm

theorem leaf_class (x y : Leaf D.link) : D.cls x.val = D.cls y.val ↔ y = x ∨ y = D.other x := by
  refine ⟨fun e => or_iff_not_imp_left.mpr (fun ne =>
    (partner_eq _ _ D.two x y ne ((D.cls_eq _ _).mp e)).symm),?_⟩
  rintro (rfl|rfl)
  · rfl
  exact (D.cls_other x).symm

def incoming := Classical.choose
  (alternating_coloring D.bridge D.other D.bridge_inv D.other_inv D.bridge_free D.other_ne)

@[simp] theorem incoming_bridge (a : Leaf D.link) : D.incoming (D.bridge a) = !D.incoming a :=
  (Classical.choose_spec (alternating_coloring D.bridge D.other
    D.bridge_inv D.other_inv D.bridge_free D.other_ne)).1 a

@[simp] theorem incoming_other (a : Leaf D.link) : D.incoming (D.other a) = !D.incoming a :=
  (Classical.choose_spec (alternating_coloring D.bridge D.other
    D.bridge_inv D.other_inv D.bridge_free D.other_ne)).2 a

abbrev Arc := {a : Leaf D.link // D.incoming a = true}

def arrive : D.Arc ↪ D.Class where
  toFun a := D.cls a.val.val
  inj' a b eq := by
    rcases (D.leaf_class _ _).mp eq with e|e
    · exact Subtype.ext e.symm
    have h := b.property
    rw [e,D.incoming_other,a.property] at h
    contradiction

def successor : Perm D.Arc where
  toFun a := ⟨D.other (D.bridge a.val),by rw [incoming_other,incoming_bridge,Bool.not_not,a.property]⟩
  invFun a := ⟨D.bridge (D.other a.val),by rw [incoming_bridge,incoming_other,Bool.not_not,a.property]⟩
  left_inv a := Subtype.ext (by dsimp only; rw [D.other_inv _,D.bridge_inv _])
  right_inv a := Subtype.ext (by dsimp only; rw [D.bridge_inv _,D.other_inv _])

theorem arrive_succ (a : D.Arc) : D.arrive (D.successor a) = D.cls (D.bridge a.val).val :=
  D.cls_other _

theorem arc_exists (d : Leaf D.link) :
    ∃ a : D.Arc, a.val = d ∨ D.bridge a.val = d := by
  cases h : D.incoming d
  · exact ⟨⟨D.bridge d,by rw [D.incoming_bridge,h]; rfl⟩,.inr (D.bridge_inv d)⟩
  exact ⟨⟨d,h⟩,.inl rfl⟩

abbrev Closed := {c : D.Class // c ∉ Set.range D.arrive}

def names : D.Arc ⊕ D.Closed ≃ D.Class :=
  (Equiv.sumCongr (Equiv.ofInjective D.arrive D.arrive.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

def name (x : X) := D.names.symm (D.cls x)

theorem name_eq (x y : X) : D.name x = D.name y ↔ Reach D.move D.link x y :=
  D.names.symm.injective.eq_iff.trans (D.cls_eq _ _)

theorem name_onto : Function.Surjective D.name := D.names.symm.surjective.comp D.cls_onto

theorem name_arrive (a : D.Arc) : D.name a.val.val = .inl a := D.names.symm_apply_apply (.inl a)

theorem name_depart (a : D.Arc) : D.name (D.bridge a.val).val = .inl (D.successor a) :=
  D.names.symm_apply_eq.mpr (D.arrive_succ a).symm

end Cut

end
end PolygonDissection.Research.RowGraph
