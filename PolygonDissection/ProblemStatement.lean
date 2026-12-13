import Mathlib

/-!
# Problem statements (current target: generalSimpleGoal)

Unbuilt definition-only draft, intentionally not imported by the root module.
The current research target is the simple-polygon case with reflections.
The extension of the paper's Lemma 16 to reflection-allowed dissections is
not established here; the other goals below are retained for later research.
No cut graph, finite model, angle lattice, regularity, orientation, or bound on
the number of sides is assumed in the broad problem. See PROBLEM-SCOPE-AUDIT.md.
The product topology is used, but Euclidean distance is specified explicitly
(the default product metric need not be Euclidean).
-/

namespace PolygonDissection.ProblemStatement
open Set

abbrev Plane := ℝ × ℝ

def sqDist (x y : Plane) : ℝ :=
  (x.1-y.1)^2 + (x.2-y.2)^2

/-- All Euclidean rigid motions, including orientation-reversing ones. -/
structure RigidMotion where
  toEquiv : Plane ≃ Plane
  preserves : ∀ x y : Plane, sqDist (toEquiv x) (toEquiv y) = sqDist x y

def RigidImage (P Q : Set Plane) : Prop :=
  ∃ f : RigidMotion, f.toEquiv '' P = Q

/-- Arbitrarily many finite segments. No simplicity or orientation. -/
def PolygonalBoundary (P : Set Plane) : Prop :=
  ∃ n : ℕ, ∃ a b : Fin n → Plane,
    frontier P = ⋃ i, segment ℝ (a i) (b i)

/-- Polygonal sets without any connectivity requirement. -/
def PolygonalSet (P : Set Plane) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧ PolygonalBoundary P

/-- Regular polygonal sets; disconnected interiors and sets are permitted. -/
def RegularPolygonalSet (P : Set Plane) : Prop :=
  PolygonalSet P ∧ closure (interior P) = P

/-- A deliberately broad closed-set reading of connected polygonal region.
In particular point connections and holes are not excluded.
The paper's term "region" does not explicitly resolve all degeneracies. -/
def ConnectedPolygon (P : Set Plane) : Prop :=
  IsCompact P ∧ IsConnected P ∧ (interior P).Nonempty ∧ PolygonalBoundary P

/-- Connected regular-closed reading: point contacts are allowed, but
zero-width appendages are not. Distinct from both broad and interior-connected readings. -/
def RegularConnectedPolygon (P : Set Plane) : Prop :=
  ConnectedPolygon P ∧ closure (interior P) = P

/-- Alternative reading: the interior, rather than just its closure, is
connected. This is NOT silently substituted for ConnectedPolygon. -/
def InteriorConnectedPolygon (P : Set Plane) : Prop :=
  ConnectedPolygon P ∧ IsConnected (interior P)

def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def edge {n : ℕ} (v : Fin n → Plane) (i : Fin n) : Set Plane :=
  segment ℝ (v i) (v (next i))

/-- A finite embedded boundary cycle. Collinear successive edges are allowed;
intersections of different edges must be endpoints of both. -/
def SimpleBoundary (P : Set Plane) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → Plane,
    Function.Injective v ∧
    frontier P = (⋃ i, edge v i) ∧
    ∀ i j, i ≠ j → ∀ x ∈ edge v i ∩ edge v j,
      (x = v i ∨ x = v (next i)) ∧
      (x = v j ∨ x = v (next j))

/-- The domain of the existing geometric reduction. The local sides,
regular closedness, interior connectedness and orientation are conclusions,
not fields of this definition. -/
def SimplePolygon (P : Set Plane) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧ SimpleBoundary P

def square (s : ℝ) : Set Plane :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ s ∧ 0 ≤ p.2 ∧ p.2 ≤ s}

noncomputable def triangle (a : ℝ) : Set Plane :=
  convexHull ℝ ({(0,0), (a,0), (a/2, Real.sqrt 3*a/2)} : Set Plane)

noncomputable def unitAreaSide : ℝ :=
  2 / Real.sqrt (Real.sqrt 3)

/-- All pieces are specified in the first placement. Independent Euclidean
bijections give their second placement. Shared boundaries are allowed.
No disjointness of the closed pieces is imposed. In the broad nonregular
class this permits a zero-width appendage to enter another piece's interior;
the shared-boundary-only reading is distinguished below. -/
def CommonDissection (kind : Set Plane → Prop) (P Q : Set Plane) (n : ℕ) : Prop :=
  ∃ pieces : Fin n → Set Plane, ∃ f : Fin n → RigidMotion,
    (∀ i, kind (pieces i)) ∧
    (⋃ i, pieces i) = P ∧
    (⋃ i, (f i).toEquiv '' pieces i) = Q ∧
    Pairwise (fun i j => Disjoint (interior (pieces i)) (interior (pieces j))) ∧
    Pairwise (fun i j => Disjoint (interior ((f i).toEquiv '' pieces i))
      (interior ((f j).toEquiv '' pieces j)))

/-- Alternative reading of the paper's shared-boundary convention.
For closed pieces, the ordered pairwise conditions say that each intersection
is contained in both frontiers. For regular-closed pieces this agrees with
CommonDissection; for nonregular pieces it need not. Definition-only draft. -/
def SharedBoundaryDissection (kind : Set Plane → Prop) (P Q : Set Plane)
    (n : ℕ) : Prop :=
  ∃ pieces : Fin n → Set Plane, ∃ f : Fin n → RigidMotion,
    (∀ i, kind (pieces i)) ∧
    (⋃ i, pieces i) = P ∧
    (⋃ i, (f i).toEquiv '' pieces i) = Q ∧
    Pairwise (fun i j => Disjoint (pieces i) (interior (pieces j))) ∧
    Pairwise (fun i j => Disjoint ((f i).toEquiv '' pieces i)
      (interior ((f j).toEquiv '' pieces j)))

def AtMostThree (kind : Set Plane → Prop) (P Q : Set Plane) : Prop :=
  ∃ n : ℕ, n ≤ 3 ∧ CommonDissection kind P Q n

/-- Explicit normalized propositions; none is asserted as a theorem here. -/
noncomputable def NormalizedGoal (kind : Set Plane → Prop) : Prop :=
  ¬ AtMostThree kind (triangle unitAreaSide) (square 1)

/-- Arbitrary positive equal-area side lengths and arbitrary target placements.
The scalar equality is the area equality for these standard polygons.
Its equivalence with measure-theoretic equal area is a proof obligation. -/
noncomputable def GeneralGoal (kind : Set Plane → Prop) : Prop :=
  ∀ a s : ℝ, 0 < a → 0 < s → Real.sqrt 3 * a^2 = 4*s^2 →
    ∀ T S : Set Plane, RigidImage (triangle a) T → RigidImage (square s) S →
      ¬ AtMostThree kind T S

noncomputable def simpleGoal : Prop := NormalizedGoal SimplePolygon
noncomputable def interiorConnectedGoal : Prop := GeneralGoal InteriorConnectedPolygon
noncomputable def generalSimpleGoal : Prop := GeneralGoal SimplePolygon
noncomputable def regularConnectedGoal : Prop := GeneralGoal RegularConnectedPolygon
noncomputable def disconnectedGoal : Prop := GeneralGoal PolygonalSet
noncomputable def regularDisconnectedGoal : Prop := GeneralGoal RegularPolygonalSet

/-- Conservative broad reading, not an assertion of equivalence with the
paper's intended meaning of region. The ordinary mathematical equivalence
with disconnectedGoal is recorded in PROBLEM-SCOPE-AUDIT §7; no Lean
equivalence theorem has yet been checked. -/
noncomputable def originalGoal : Prop := GeneralGoal ConnectedPolygon

/-- Broad connected reading with overlap restricted to shared boundaries.
Not known equivalent to originalGoal, which uses interior-disjointness only. -/
noncomputable def sharedBoundaryGoal : Prop :=
  ∀ a s : ℝ, 0 < a → 0 < s → Real.sqrt 3 * a^2 = 4*s^2 →
    ∀ T S : Set Plane, RigidImage (triangle a) T → RigidImage (square s) S →
      ¬ ∃ n : ℕ, n ≤ 3 ∧ SharedBoundaryDissection ConnectedPolygon T S n

end PolygonDissection.ProblemStatement
