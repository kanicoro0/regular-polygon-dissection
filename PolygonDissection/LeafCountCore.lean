import PolygonDissection.LeafPairTransport
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
The only graph estimate used here is an explicit parameter,
instantiated by ReducedIncidence.connected_edge_lower_bound in LeafComponentCount. Representatives are selected once by an
injective natural key; the two involutions have disjoint edge tags.
-/
namespace PolygonDissection.LeafCountCore
open LeafPairTransport
noncomputable section

universe u

/-- The interface of the existing connected-edge lower bound, isolated
so the finite cardinal arithmetic can be checked without linear algebra. -/
abbrev Adj {V E : Type u} (u v : E → V) (a b : V) : Prop :=
  ∃ e, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)

def EdgeLowerBound : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E]
    (r : V) (u v : E → V),
    (∀ a, Relation.ReflTransGen (Adj u v) r a) →
    Fintype.card V ≤ Fintype.card E + 1

abbrev Rep {X : Type*} (key : X → ℕ) (f : X → X) :=
  {x : X // key x < key (f x)}

abbrev Moved {X : Type*} (f : X → X) := {x : X // f x ≠ x}

/-- One representative and one bit enumerate exactly the moved points. -/
def repEquiv {X : Type*} (key : X → ℕ) (hk : Function.Injective key)
    (f : X → X) (hf : Function.Involutive f) :
    Rep key f × Bool ≃ Moved f where
  toFun d := if d.2 then
      ⟨f d.1.val,fun h => (ne_of_lt d.1.property) (congrArg key ((hf d.1.val).symm.trans h))⟩
    else
      ⟨d.1.val,fun h => (ne_of_lt d.1.property) (congrArg key h.symm)⟩
  invFun x := if h : key x.val < key (f x.val) then
      (⟨x.val,h⟩,false)
    else
      (⟨f x.val,by
        rw [hf]
        exact lt_of_le_of_ne (le_of_not_gt h) (fun e => x.property (hk e))⟩,true)
  left_inv := by
    rintro ⟨⟨x,hx⟩,b⟩
    cases b
    · simp [hx]
    · have hn : ¬ key (f x) < key x := not_lt_of_ge hx.le
      simp [hf x,hn]
  right_inv := by
    intro x
    by_cases h : key x.val < key (f x.val)
    · simp [h]
    · simp [h,hf x.val]

theorem card_moved {X : Type*} [Finite X]
    (key : X → ℕ) (hk : Function.Injective key)
    (f : X → X) (hf : Function.Involutive f) :
    Nat.card (Moved f) = 2 * Nat.card (Rep key f) := by
  classical
  letI : Fintype (Rep key f) := Fintype.ofFinite _
  letI : Fintype (Moved f) := Fintype.ofFinite _
  have h := Fintype.card_congr (repEquiv key hk f hf)
  rw [Fintype.card_prod,Fintype.card_bool] at h
  simp only [Nat.card_eq_fintype_card]
  omega

/-- In a connected finite two-involution system the number of fixed
points of I is even and at most two. In particular if there is a leaf
then there are exactly two. -/
theorem connected_leaf_count {X : Type u} [Fintype X]
    (bound : EdgeLowerBound.{u})
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) (a : Leaf I)
    (hconn : ∀ x, Reach C I a.val x) :
    Nat.card (Leaf I) = 2 := by
  classical
  let key : X → ℕ := fun x => (Fintype.equivFin X x).val
  have hk : Function.Injective key := fun x y h =>
    (Fintype.equivFin X).injective (Fin.ext h)
  let E := Rep key C ⊕ Rep key I
  let u : E → X := Sum.elim Subtype.val Subtype.val
  let v : E → X := Sum.elim (fun x => C x.val) (fun x => I x.val)
  letI : Fintype (Rep key C) := Fintype.ofFinite _
  letI : Fintype (Rep key I) := Fintype.ofFinite _
  letI : Fintype (Moved C) := Fintype.ofFinite _
  letI : Fintype (Moved I) := Fintype.ofFinite _
  letI : Fintype (Leaf I) := Fintype.ofFinite _
  letI : Fintype E := Fintype.ofFinite _
  have hCcount := card_moved key hk C hC
  have hIcount := card_moved key hk I hI
  let efull : Moved C ≃ X :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,hfree x⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun _ => rfl }
  have hfull : Nat.card (Moved C) = Nat.card X := Nat.card_congr efull
  let esplit : Leaf I ⊕ Moved I ≃ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : I x = x then Sum.inl ⟨x,h⟩ else Sum.inr ⟨x,h⟩
      left_inv := by
        rintro (x | x)
        · simp [x.property]
        · simp [x.property]
      right_inv := by
        intro x
        by_cases h : I x = x <;> simp [h] }
  have hsplit := Nat.card_congr esplit
  rw [Nat.card_sum] at hsplit
  have hE : Nat.card E = Nat.card (Rep key C) + Nat.card (Rep key I) := by
    rw [Nat.card_sum]
  have hcstep (x : X) : Adj u v x (C x) := by
    by_cases h : key x < key (C x)
    · exact ⟨Sum.inl ⟨x,h⟩,Or.inl ⟨rfl,rfl⟩⟩
    · have h' : key (C x) < key x :=
        lt_of_le_of_ne (le_of_not_gt h) (fun he => hfree x (hk he))
      have hr : key (C x) < key (C (C x)) := by rwa [hC]
      exact ⟨Sum.inl ⟨C x,hr⟩,Or.inr ⟨rfl,hC x⟩⟩
  have histep (x : X) : Relation.ReflTransGen (Adj u v) x (I x) := by
    by_cases he : I x = x
    · rw [he]
    by_cases h : key x < key (I x)
    · exact Relation.ReflTransGen.single ⟨Sum.inr ⟨x,h⟩,Or.inl ⟨rfl,rfl⟩⟩
    · have h' : key (I x) < key x :=
        lt_of_le_of_ne (le_of_not_gt h) (fun hh => he (hk hh))
      have hr : key (I x) < key (I (I x)) := by rwa [hI]
      exact Relation.ReflTransGen.single ⟨Sum.inr ⟨I x,hr⟩,Or.inr ⟨rfl,hI x⟩⟩
  have hg (x : X) : Relation.ReflTransGen (Adj u v) a.val x := by
    have h := hconn x
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      rcases hbc with he | he
      · rw [he]
        exact ih.tail (hcstep b)
      · rw [he]
        exact ih.trans (histep b)
  have hlower := bound X E a.val u v hg
  have hpos : 0 < Fintype.card (Leaf I) := Fintype.card_pos_iff.mpr ⟨a⟩
  simp only [Nat.card_eq_fintype_card] at hCcount hIcount hfull hE hsplit ⊢
  omega

/-- Restrict the two involutions to a reachable component and identify
its fixed points with the original reachable leaves. -/
theorem component_leaf_count {X : Type u} [Fintype X]
    (bound : EdgeLowerBound.{u})
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) [Fintype (Leaf I)] (a : Leaf I) :
    (componentLeaves C I a).card = 2 := by
  classical
  let K := {x : X // Reach C I a.val x}
  let c : K → K := fun x => ⟨C x.val,x.property.tail (Or.inl rfl)⟩
  let i : K → K := fun x => ⟨I x.val,x.property.tail (Or.inr rfl)⟩
  have hc : Function.Involutive c := fun x => Subtype.ext (hC x.val)
  have hi : Function.Involutive i := fun x => Subtype.ext (hI x.val)
  have hf : ∀ x, c x ≠ x := fun x h => hfree x.val (congrArg Subtype.val h)
  let root : K := ⟨a.val,Relation.ReflTransGen.refl⟩
  let leaf : Leaf i := ⟨root,Subtype.ext a.property⟩
  have hconn (x : K) : Reach c i root x := by
    have h : ∃ y : K, y.val = x.val ∧ Reach c i root y :=
      lift_reach C I c i Subtype.val (fun _ => rfl) (fun _ => rfl) root x.property
    obtain ⟨y,hy,hr⟩ := h
    have he : y = x := Subtype.ext hy
    rwa [he] at hr
  letI : Fintype K := Fintype.ofFinite _
  have hcount := connected_leaf_count bound c i hc hi hf leaf hconn
  let S := componentLeaves C I a
  let e : Leaf i ≃ ↥S :=
    { toFun := fun x => ⟨⟨x.val.val,congrArg Subtype.val x.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.val.property⟩⟩
      invFun := fun x => ⟨⟨x.val.val,(Finset.mem_filter.mp x.property).2⟩,
        Subtype.ext x.val.property⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext (Subtype.ext rfl) }
  letI : Fintype (Leaf i) := Fintype.ofFinite _
  have he := Nat.card_congr e
  rw [hcount,Nat.card_eq_fintype_card,Fintype.card_coe] at he
  exact he.symm

theorem uniqueOther_of_involutions {X : Type u} [Fintype X]
    (bound : EdgeLowerBound.{u})
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) :
    UniqueOther C I := by
  classical
  letI : Fintype (Leaf I) := Fintype.ofFinite _
  exact uniqueOther_of_card_two C I (component_leaf_count bound C I hC hI hfree)

end
end PolygonDissection.LeafCountCore
