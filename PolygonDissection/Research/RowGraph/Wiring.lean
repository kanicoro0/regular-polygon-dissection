import PolygonDissection.Research.RowGraph.Alternating

/-! # Unoriented row data from intervals and actual local links

No connectedness, global orientation or labelling of paths is assumed.
All breaks, signs and through marks are read at the two coordinates
of successive intervals. Reflections occur in the transport bit.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

variable {I : Type*}

/-- Half-open coordinates along the individual rows before choosing
the direction in which a boundary circuit will be read. -/
structure Track (I : Type*) where
  next : Perm I
  l : I → ℝ
  r : I → ℝ
  kind : I → Bool

namespace Track
variable (T : Track I)

def gap (i : I) := T.r i ≠ T.l (T.next i)
def len (i : I) := |T.r i - T.l i|
def neg (i : I) : Bit := if T.r i < T.l i then 1 else 0
def mark (i : I) := T.neg i = T.neg (T.next i) ∧ ¬T.gap i

/-- There is one break with an entirely increasing bank, or two
distinct folds with no break. A run of just two matched edges has
already been deleted. -/
structure Ordered (α : ℝ) : Prop where
  size : ∀ i, T.l i ≠ T.r i
  shore : ∀ i, T.kind (T.next i) = T.kind i
  reset : ∀ i, T.gap i → T.r i - T.l (T.next i) = if T.kind i then α else 1
  rim : ∀ i, T.gap i → ∀ j, T.next.SameCycle i j → T.neg j = 0 ∧ (T.gap j → j = i)
  folds : ∀ i, (∀ j, T.next.SameCycle i j → ¬T.gap j) →
    ∃ a b, T.next.SameCycle i a ∧ T.next.SameCycle i b ∧ a ≠ b ∧
      (∀ j, T.next.SameCycle i j → (T.neg j ≠ T.neg (T.next j) ↔ j = a ∨ j = b)) ∧
      ∃ j, T.next.SameCycle i j ∧ T.mark j

/-- Endpoints at link i: the ending port of i and the starting port
of the next interval. -/
def port (i : I) (b : Bool) : I × Bool := (if b then i else T.next i,b)

def node (d : I × Bool) := if d.2 then d.1 else T.next.symm d.1

theorem port_true (i : I) : T.port i true = (i,true) := rfl
theorem port_false (i : I) : T.port i false = (T.next i,false) := rfl

@[simp] theorem at_port (i : I) (b : Bool) : T.node (T.port i b) = i := by
  cases b <;> simp [port,Track.node]

@[simp] theorem port_at (d : I × Bool) : T.port (T.node d) d.2 = d := by
  rcases d with ⟨i,b⟩
  cases b <;> simp [port,Track.node]

theorem port_inj {i j : I} {b c : Bool} (h : T.port i b = T.port j c) :
    i = j ∧ b = c :=
  ⟨by simpa only [at_port] using congrArg T.node h,congrArg Prod.snd h⟩

def across (d : I × Bool) := T.port (T.node d) (!d.2)

@[simp] theorem across_port (i : I) (b : Bool) :
    T.across (T.port i b) = T.port i (!b) := by rw [across,at_port]; rfl

theorem across_inv : Function.Involutive T.across := by
  intro d
  change T.across (T.port (T.node d) (!d.2)) = _
  rw [across_port,Bool.not_not,port_at]

theorem across_ne (d) : T.across d ≠ d :=
  fun e => Bool.not_ne_self _ (congrArg Prod.snd e)

def join (d : I × Bool) := if T.gap (T.node d) then d else T.across d

theorem join_eq (d : I × Bool) : T.join d = d ↔ T.gap (T.node d) := by
  rw [join]
  split
  · exact iff_of_true rfl ‹_›
  exact iff_of_false (T.across_ne _) ‹_›

theorem join_port (i : I) (b : Bool) :
    T.join (T.port i b) = if T.gap i then T.port i b else T.port i (!b) := by
  rw [join,at_port,across_port]

theorem join_inv : Function.Involutive T.join := by
  intro d
  change T.join (if T.gap (T.node d) then d else T.across d) = _
  split
  · exact (T.join_eq _).mpr ‹_›
  rename_i n
  rw [join,if_neg (by rw [across,at_port]; exact n),T.across_inv _]

def bridge (a : Leaf T.join) : Leaf T.join :=
  ⟨T.across a.val,(T.join_eq _).mpr (by rw [across,at_port]; exact (T.join_eq _).mp a.property)⟩

end Track

/-- Pairing intervals is independent of a reading direction on each
row. Both ports of a pair share the same reversal bit. -/
structure Wiring (I : Type*) extends Track I where
  swap : I → I
  flip : I → Bool
  swap_inv : Function.Involutive swap
  swap_ne : ∀ i, swap i ≠ i
  flip_swap : ∀ i, flip (swap i) = flip i
  iso : ∀ i, toTrack.len (swap i) = toTrack.len i

namespace Wiring
variable (W : Wiring I)

def move (d : I × Bool) : I × Bool := (W.swap d.1, xor d.2 (W.flip d.1))

theorem move_inv : Function.Involutive W.move := by
  rintro ⟨i,b⟩
  simp [move,W.swap_inv _,W.flip_swap]

theorem move_ne (d) : W.move d ≠ d := fun e => W.swap_ne _ (congrArg Prod.fst e)

def cut : Cut (I × Bool) where
  move := W.move
  link := W.join
  move_inv := W.move_inv
  link_inv := W.join_inv
  move_free := W.move_ne
  bridge := W.bridge
  bridge_inv _ := Subtype.ext (W.across_inv _)
  bridge_free _ e := W.across_ne _ (congrArg Subtype.val e)

open Finset in
@[to_additive port_sum]
theorem port_product [Fintype I] {M : Type*} [CommMonoid M] (z : I × Bool → M) :
    (∏ d, z d) = ∏ i, z (i,true) * z (W.next i,false) := by
  rw [Fintype.prod_prod_type]
  simp_rw [Fintype.prod_bool]
  rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp W.next (fun i => z (i,false))]

theorem class_step {i} (h : ¬W.gap i) :
    W.cut.cls (W.next i,false) = W.cut.cls (i,true) := by
  have t : W.cut.cls (W.join (W.port i true)) = W.cut.cls (W.port i true) := W.cut.cls_link _
  rw [Track.join_port,if_neg h] at t
  exact t

def Connected := ∀ i j, Relation.EqvGen (fun x y => W.next x = y ∨ W.swap x = y) i j
end Wiring

end
end PolygonDissection.Research.RowGraph
