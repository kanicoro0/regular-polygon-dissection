import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Card

/-!
# Leaf partners and transport through endpoint slots

The only counting input is UniqueOther: each fixed point of the second
involution has exactly one other fixed point in its two-involution
component. This is the separate finite counting lemma from
OCCURRENCE-INVOLUTIONS §7.1. No periodic indexing, path lengths,
constant sheet cardinalities or graph quotients occur here.
-/
namespace PolygonDissection.LeafPairTransport

def Step {X : Type*} (C I : X → X) (x y : X) : Prop :=
  y = C x ∨ y = I x

abbrev Reach {X : Type*} (C I : X → X) :=
  Relation.ReflTransGen (Step C I)

abbrev Leaf {X : Type*} (I : X → X) := {x : X // I x = x}

def UniqueOther {X : Type*} (C I : X → X) : Prop :=
  ∀ a : Leaf I, ∃! b : Leaf I, b ≠ a ∧ Reach C I a.val b.val

theorem step_symmetric {X : Type*} (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I) :
    Symmetric (Step C I) := by
  intro a b h
  rcases h with h | h
  · left
    rw [h,hC]
  · right
    rw [h,hI]

theorem reach_symmetric {X : Type*} (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I) :
    Symmetric (Reach C I) :=
  Relation.ReflTransGen.symmetric (step_symmetric C I hC hI)

noncomputable def partner {X : Type*} (C I : X → X)
    (h : UniqueOther C I) (a : Leaf I) : Leaf I :=
  Classical.choose (h a)

theorem partner_spec {X : Type*} (C I : X → X)
    (h : UniqueOther C I) (a : Leaf I) :
    partner C I h a ≠ a ∧ Reach C I a.val (partner C I h a).val :=
  (Classical.choose_spec (h a)).1

theorem partner_eq {X : Type*} (C I : X → X)
    (h : UniqueOther C I) (a b : Leaf I)
    (hne : b ≠ a) (hr : Reach C I a.val b.val) :
    partner C I h a = b :=
  ((Classical.choose_spec (h a)).2 b ⟨hne,hr⟩).symm

theorem partner_involutive {X : Type*} (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (h : UniqueOther C I) :
    Function.Involutive (partner C I h) := by
  intro a
  have hs := partner_spec C I h a
  exact partner_eq C I h _ a (Ne.symm hs.1)
    (reach_symmetric C I hC hI hs.2)

/-- Any invariant is inherited by the partner, with no path data. -/
theorem reach_invariant {X L : Type*} (C I : X → X) (f : X → L)
    (hC : ∀ x, f (C x) = f x) (hI : ∀ x, f (I x) = f x)
    {a b : X} (hr : Reach C I a b) : f b = f a := by
  induction hr with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rcases hbc with h | h
    · rw [h,hC]; exact ih
    · rw [h,hI]; exact ih

theorem map_reach {X Y : Type*} (C I : X → X) (C' I' : Y → Y)
    (p : Y → X) (hC : ∀ y, p (C' y) = C (p y))
    (hI : ∀ y, p (I' y) = I (p y))
    {a b : Y} (hr : Reach C' I' a b) : Reach C I (p a) (p b) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    apply ih.tail
    rcases hbc with h | h
    · left
      rw [h,hC]
    · right
      rw [h,hI]

/-- Lift any finite reach from the given starting slot. There is no
assumption on the size of the fibers, and no sheet construction. -/
theorem lift_reach {X Y : Type*} (C I : X → X) (C' I' : Y → Y)
    (p : Y → X) (hC : ∀ y, p (C' y) = C (p y))
    (hI : ∀ y, p (I' y) = I (p y))
    (a : Y) {b : X} (hr : Reach C I (p a) b) :
    ∃ z : Y, p z = b ∧ Reach C' I' a z := by
  induction hr with
  | refl => exact ⟨a,rfl,Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨z,hz,haz⟩ := ih
    rcases hbc with h | h
    · exact ⟨C' z,(hC z).trans (by rw [hz,h]),haz.tail (Or.inl rfl)⟩
    · exact ⟨I' z,(hI z).trans (by rw [hz,h]),haz.tail (Or.inr rfl)⟩

def mapLeaf {X Y : Type*} (I : X → X) (I' : Y → Y)
    (p : Y → X) (hfix : ∀ y, I' y = y → I (p y) = p y)
    (a : Leaf I') : Leaf I :=
  ⟨p a.val,hfix a.val a.property⟩

/-- Unique other leaves commute with a projection preserving and
reflecting leaf status. No assumption of two-element fibers is needed. -/
theorem partner_projection {X Y : Type*}
    (C I : X → X) (C' I' : Y → Y)
    (h : UniqueOther C I) (h' : UniqueOther C' I')
    (p : Y → X) (hC : ∀ y, p (C' y) = C (p y))
    (hI : ∀ y, p (I' y) = I (p y))
    (hfix : ∀ y, I' y = y ↔ I (p y) = p y)
    (a : Leaf I') :
    p (partner C' I' h' a).val =
      (partner C I h (mapLeaf I I' p (fun y => (hfix y).mp) a)).val := by
  let aa := mapLeaf I I' p (fun y => (hfix y).mp) a
  let b := partner C I h aa
  have hb := partner_spec C I h aa
  have hr : Reach C I (p a.val) b.val := hb.2
  obtain ⟨z,hz,hreach⟩ := lift_reach C I C' I' p hC hI a.val hr
  have hzfix : I' z = z := (hfix z).mpr (by rw [hz]; exact b.property)
  let zz : Leaf I' := ⟨z,hzfix⟩
  have hne : zz ≠ a := by
    intro he
    apply hb.1
    apply Subtype.ext
    change b.val = p a.val
    exact hz.symm.trans (congrArg p (congrArg Subtype.val he))
  have he := partner_eq C' I' h' a zz hne hreach
  rw [he]
  exact hz

/-- The flip of the two slots of the same edge commutes with the
partner whenever it commutes with the two input involutions.
Injectivity, not a separate component isomorphism, gives distinctness. -/
theorem partner_commutes {X : Type*} (C I V : X → X)
    (h : UniqueOther C I)
    (hVC : ∀ a, V (C a) = C (V a))
    (hVI : ∀ a, V (I a) = I (V a))
    (hinj : Function.Injective V) (a : Leaf I) :
    V (partner C I h a).val =
      (partner C I h
        (mapLeaf I I V (fun x hx => (hVI x).symm.trans (congrArg V hx)) a)).val := by
  let v := mapLeaf I I V (fun x hx => (hVI x).symm.trans (congrArg V hx))
  have hs := partner_spec C I h a
  have hne : v (partner C I h a) ≠ v a := by
    intro he
    apply hs.1
    exact Subtype.ext (hinj (congrArg Subtype.val he))
  have hr : Reach C I (v a).val (v (partner C I h a)).val :=
    map_reach C I C I V hVC hVI hs.2
  exact (congrArg Subtype.val (partner_eq C I h (v a) _ hne hr)).symm


noncomputable def componentLeaves {X : Type*} (C I : X → X)
    [Fintype (Leaf I)] (a : Leaf I) : Finset (Leaf I) := by
  classical
  exact Finset.univ.filter (fun b => Reach C I a.val b.val)

/-- The component counting theorem only needs to supply cardinality
two for the reachable fixed points. Extract its unique other leaf
without any ordered representative or enumeration of the orbit. -/
theorem uniqueOther_of_card_two {X : Type*} (C I : X → X)
    [Fintype (Leaf I)]
    (hcount : ∀ a : Leaf I, (componentLeaves C I a).card = 2) :
    UniqueOther C I := by
  classical
  intro a
  let S := componentLeaves C I a
  have ha : a ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ a,Relation.ReflTransGen.refl⟩
  have hc : S.card = 2 := hcount a
  have hcard : (S.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha,hc]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hcard
  have hmem : b ∈ S.erase a := by rw [hb]; simp
  have hs := Finset.mem_erase.mp hmem
  refine ⟨b,⟨hs.1,(Finset.mem_filter.mp hs.2).2⟩,?_⟩
  intro c hc'
  have hm : c ∈ S.erase a :=
    Finset.mem_erase.mpr ⟨hc'.1,Finset.mem_filter.mpr ⟨Finset.mem_univ c,hc'.2⟩⟩
  rw [hb] at hm
  exact Finset.mem_singleton.mp hm


/-- A map on the two endpoint bits commuting with bit flip is uniquely
described by the image of false. This is the exact xor convention of
the finite Assignment, not a separate direction choice. -/
theorem bit_map_xor (f : Bool → Bool)
    (h : ∀ b, f (!b) = !(f b)) (b : Bool) :
    f b = Bool.xor b (f false) := by
  cases b
  · cases hf : f false <;> simp [hf]
  · have he := h false
    cases hf : f false <;> simpa [hf] using he

/-- For an involutive pairing of leaf indices with an involutive slot
map over it, the xor bit is the same at both paired leaves. -/
theorem paired_xor_symmetric {A : Type*} (p : A → A)
    (r : A → Bool) (M : A × Bool → A × Bool)
    (hM : Function.Involutive M)
    (hform : ∀ a b, M (a,b) = (p a,Bool.xor b (r a))) :
    ∀ a, r (p a) = r a := by
  intro a
  have h0 : M (a,false) = (p a,r a) := by
    rw [hform]
    cases r a <;> rfl
  have he : M (p a,r a) = (a,false) := by
    have h := hM (a,false)
    change M (M (a,false)) = (a,false) at h
    rw [h0] at h
    exact h
  have h := congrArg Prod.snd he
  rw [hform] at h
  change Bool.xor (r a) (r (p a)) = false at h
  cases ha : r a <;> cases hp : r (p a) <;> simp_all

end PolygonDissection.LeafPairTransport
