import PolygonDissection.Research.RowGraph.NoHalf

/-! # Two complete sides seen from the same triangular apex

First force adjacency by the diameter obstruction. Then read the
two extreme rays of the triangle at the three-vertex chain.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}

/-- This records ownership of the whole side by one true edge. -/
def Owns (R : Set Plane) (s : Fin 6) := trueEdge R (V s) (V (s+1))

/-- A pair of consecutive sides beginning at the image of the apex,
in either orientation. -/
def Hook (R : Set Plane) (i j l : Fin 6) :=
  trueEdge R (V i) (V j) ∧ trueEdge R (V j) (V l) ∧
    sqDist (V j) (V i) = 1 ∧ sqDist (V l) (V j) = 1 ∧ sqDist (V l) (V i) = 3

/-- Two cyclic indices differ by zero, one or two steps in
either direction, or a half-turn. -/
theorem choices (i p : Fin 6) :
    p = i ∨ p = i+1 ∨ i = p+1 ∨ p = i+2 ∨ i = p+2 ∨ p = i+3 := by
  obtain ⟨r,h⟩ := (Equiv.addLeft i).surjective p
  change i+r = p at h
  subst p
  simp only [add_assoc,add_eq_left,add_right_inj,left_eq_add]
  omega

include D pos eq three

/-- Nonconsecutive complete sides contain both endpoints of a
diameter and a long chord from each. This forces the diameter
itself to be a piece edge, which is impossible. -/
theorem adjacent {p q : Fin 6} (n : p ≠ q) (x : Owns (Q k) p) (y : Owns (Q k) q) :
    q = p+1 ∨ p = q+1 := by
  have far {s t : Fin 6} (u : Owns (Q k) s) (v : Owns (Q k) t)
      (h : t = s+2 ∨ t = s+3) : False := by
    obtain ⟨a,b⟩ := ends (D.right.pieces k) u
    obtain ⟨c,d⟩ := ends (D.right.pieces k) v
    have l := long (s+1)
    rw [add_assoc,show (1:Fin 6)+2 = 3 by decide] at l
    apply no_diameter D pos eq three (k := k) (i := s)
    rcases h with rfl|rfl
    · rw [add_assoc,show (2:Fin 6)+1 = 3 by decide] at d
      exact forced_diameter D pos eq three a d c b (diam s) (long s) l
    rw [add_assoc,show (3:Fin 6)+1 = 4 by decide] at d
    have r := long (s+4)
    rw [add_assoc,show (4:Fin 6)+2 = 0 by decide,add_zero,dist_comm] at r
    exact forced_diameter D pos eq three a c d b (diam s) r l
  rcases choices p q with e|e|e|e|e|e
  · exact (n e.symm).elim
  · exact .inl e
  · exact .inr e
  · exact (far x y (.inl e)).elim
  · exact (far y x (.inl e)).elim
  exact (far x y (.inr e)).elim

variable (ap : T a t ∈ P k)
include ap

/-- The two-step chord forces the apex to be a hexagon vertex.
At the middle vertex the angle would be obtuse. Anywhere outside
the chain, both extreme rays would close a quadrilateral. -/
theorem chain_shape {p : Fin 6} (x : Owns (Q k) p) (y : Owns (Q k) (p+1)) :
    (∀ r, Owns (Q k) r → r = p ∨ r = p+1) ∧
    ∃ i j l : Fin 6, (f k).toEquiv (T a t) = V i ∧ Hook (Q k) i j l := by
  constructor
  · intro r z
    by_cases n : p = r
    · exact .inl n.symm
    rcases adjacent D pos eq three n x z with h|h
    · exact .inr h
    subst p
    unfold Owns at x y
    rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at x y
    rw [add_assoc,show (2:Fin 6)+1 = 3 by decide] at y
    exact (no_three D pos eq three z x y).elim
  have s := short (p+1)
  unfold Owns at y
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at s y
  obtain ⟨l,_⟩ := ends (D.right.pieces k) x
  obtain ⟨_,r⟩ := ends (D.right.pieces k) y
  obtain ⟨i,e⟩ := (chord D pos ap rfl r l (unit _) (unit _) (long p)).1
  by_cases hl : i = p
  · subst i
    exact ⟨p,p+1,p+2,e.symm,x,y,short p,s,long p⟩
  by_cases hr : i = p+2
  · subst i
    exact ⟨p+2,p+1,p,e.symm,RegularHull.reverse y,RegularHull.reverse x,
      (dist_comm ..).trans s,(dist_comm ..).trans (short p),(dist_comm ..).trans (long p)⟩
  have m : p+1 ≠ i := by
    rintro rfl
    have h := acute D pos e.symm r l (v_inj.ne (by rw [Ne,add_right_inj];decide))
      (v_inj.ne (by rw [Ne,left_eq_add];decide))
    have u := short p
    rw [dist_comm] at u
    linarith [dot_polarization (V (p+2)) (V p) (V (p+1)),long p]
  have left := extremal D pos eq three ap e.symm _ _ hl hr l r
    ((dist_comm ..).trans (long p))
  have right := extremal D pos eq three ap e.symm _ _ hr hl r l (long p)
  exact (no_four D pos three x y (RegularHull.reverse right) left
    (by rw [Ne,left_eq_add];decide) m).elim

theorem pair_shape {p q : Fin 6} (n : p ≠ q) (x : Owns (Q k) p) (y : Owns (Q k) q) :
    (∀ r, Owns (Q k) r → r = p ∨ r = q) ∧
    ∃ i j l : Fin 6, (f k).toEquiv (T a t) = V i ∧ Hook (Q k) i j l := by
  rcases adjacent D pos eq three n x y with rfl|rfl
  · exact chain_shape D pos eq three ap x y
  exact (chain_shape D pos eq three ap y x).imp_left fun e z h => (e z h).symm

end
end PolygonDissection.Research.RowGraph.Hex
