import PolygonDissection.Research.LeafTransport.Itinerary
import PolygonDissection.ProblemStatement

/-! # Chronological words on flag occurrences

The word contains the departing flag of each crossing. Ownership and shore
are read from that flag. Local joins change the flag but contribute no letter.
A block may itself be the full word of an earlier transport. -/
namespace PolygonDissection.Research.LeafTransport
open AlternatingLeaf LeafPairTransport ProblemStatement

variable {X L P : Type*}

/-- Crossing occurrences up to, but excluding, the step at index `n`. -/
def crossings (C I : X → X) (a : X) : ℕ → List X
  | 0 => []
  | n+1 => if n % 2 = 0 then crossings C I a n ++ [alt C I a n] else crossings C I a n

/-- Apply a list of maps in chronological order. -/
def evalWord (letter : L → Equiv.Perm P) : List L → Equiv.Perm P
  | [] => Equiv.refl _
  | l :: ls => (letter l).trans (evalWord letter ls)

theorem evalWord_append (letter : L → Equiv.Perm P) (s t : List L) :
    evalWord letter (s ++ t) = (evalWord letter s).trans (evalWord letter t) := by
  induction s with
  | nil => rfl
  | cons l ls ih => rw [List.cons_append,evalWord,ih]; rfl

/-- Every prefix carries the actual initial point to its intermediate image. -/
theorem prefix_position (C I : X → X) (point : X → P) (emit : X → List L)
    (letter : L → Equiv.Perm P)
    (hc : ∀ x, evalWord letter (emit x) (point x) = point (C x))
    (hi : ∀ x, point (I x) = point x) (a : X) (n : ℕ) :
    evalWord letter ((crossings C I a n).flatMap emit) (point a) = point (alt C I a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n % 2 = 0
    · simp only [crossings, hn, if_true, List.flatMap_append, List.flatMap_singleton,
        evalWord_append, Equiv.trans_apply, ih, hc, alt]
    · simpa only [crossings, hn, if_false, alt, hi] using ih

/-- The second-stage letters are the *expanded first-hit itineraries*.
The first- and second-stage choices of a partner may come from the old library. -/
theorem eliminated_word [Finite X] (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I) (h : UniqueOther C I)
    (J : Leaf I → Leaf I) (hJ : Function.Involutive J)
    (h₂ : UniqueOther (partner C I h) J) (a : Leaf J)
    (point : X → P) (motion : X → Equiv.Perm P)
    (hc : ∀ x, motion x (point x) = point (C x))
    (hi : ∀ x, point (I x) = point x) (hj : ∀ x : Leaf I, point (J x).val = point x.val) :
    let M := partner C I h
    let inner := fun x : Leaf I => crossings C I x.val (hit C I hC hI x.val x.property)
    let t := hit M J (partner_involutive C I hC hI h) hJ a.val a.property
    evalWord motion ((crossings M J a.val t).flatMap inner) (point a.val.val) =
      point (partner M J h₂ a).val.val := by
  dsimp only
  let M := partner C I h
  have hm := partner_involutive C I hC hI h
  rw [partner_eq_hit M J hm hJ h₂ a]
  apply prefix_position M J (fun x => point x.val) _ motion _ hj
  intro x
  dsimp only [M]
  rw [partner_eq_hit C I hC hI h x]
  simpa using prefix_position C I point (fun d => [d]) motion hc hi x.val
    (hit C I hC hI x.val x.property)

/-- Read the actual owner motion forwards on the source shore, backwards on
the target shore. The full Euclidean equivalence is used, including reflections. -/
def ownerLetter {O : Type*} (motion : O → RigidMotion)
    (owner : X → O) (back : X → Bool) (x : X) : Equiv.Perm Plane :=
  if back x then (motion (owner x)).toEquiv.symm else (motion (owner x)).toEquiv

theorem ownerLetter_reverse {O : Type*} (motion : O → RigidMotion) (owner : X → O)
    (back : X → Bool) (C : X → X) (ho : ∀ x, owner (C x) = owner x)
    (hb : ∀ x, back (C x) = !(back x)) (x : X) :
    ownerLetter motion owner back (C x) = (ownerLetter motion owner back x).symm := by
  simp only [ownerLetter, ho, hb]
  cases back x <;> rfl

theorem rigid_word_preserves {O : Type*} (motion : O → RigidMotion) (owner : X → O)
    (back : X → Bool) (word : List X) (x y : Plane) :
    let g := evalWord (ownerLetter motion owner back) word
    sqDist (g x) (g y) = sqDist x y := by
  induction word generalizing x y with
  | nil => rfl
  | cons l ls ih =>
    change sqDist (evalWord _ ls _) (evalWord _ ls _) = _
    rw [ih]
    simp only [ownerLetter]
    split
    · exact ((motion (owner l)).preserves _ _).symm.trans (by simp)
    · exact (motion (owner l)).preserves x y

end PolygonDissection.Research.LeafTransport
