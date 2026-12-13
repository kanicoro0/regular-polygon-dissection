import PolygonDissection.Research.MeasureDissection
import PolygonDissection.Research.TriangleSquare

/-! Import-only clients for the three main statements of the manuscript.
The names below are local to this file. They add no dependencies to the
audited library. In particular, keep the *given* family for the count
of shared boundary points at equality. -/
namespace RegularPolygonPaper
open PolygonDissection PolygonDissection.Research
open RowGraph ProblemStatement InteriorScope MeasureTheory

variable {H G : Set Plane} {m n : ℕ} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G)
    (a : Regular H m L) (b : Regular G n M)
include p q a b

theorem three :
    (AtMostThree SimplePolygon H G ↔ m = n ∧ L = M) ∧
    (AtMostThree InteriorConnectedPolygon H G ↔ m = n ∧ L = M) :=
  ⟨small_regular_iff p q a b, small_regular_iff_interior p q a b⟩

/-- The square specialization uses ⌈n/4⌉ = (n+3)/4 in natural arithmetic. -/
theorem many {k : ℕ} (ne : m ≠ n) (P : Fin k → Set Plane) (f : Fin k → RigidMotion)
    (piece : ∀ i, SimplePolygon (P i))
    (left : (⋃ i, P i) = H) (right : (⋃ i, (f i).toEquiv '' P i) = G)
    (dis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (moved : Pairwise (fun i j =>
      Disjoint (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j)))) :
    m + n + 6 ≤ 4 * k + W m n ∧
    (m.gcd n < W m n → m + n + 6 = 4 * k + W m n →
      let Q := fun i => (f i).toEquiv '' P i
      {x | Joint H P x}.Finite ∧ {x | Joint G Q x}.Finite ∧
      2 * {x | Joint H P x}.ncard + A m ≤ m ∧
      2 * {x | Joint G Q x}.ncard + A n ≤ n) ∧
    (m = 4 → (n+3)/4 + (if n%4 = 2 then 1 else 2) ≤ k) := by
  have le := Regular.bound p q a b ne ⟨P, f, piece, left, right, dis, moved⟩
  let Q := fun i => (f i).toEquiv '' P i
  have piece' (i) : SimplePolygon (Q i) := by
    apply ProblemNormalization.simplePolygon_image (f i).toEquiv 1 one_ne_zero _ (piece i)
    intro x y
    rw [one_mul]
    exact (f i).preserves x y
  have t : Tiling H P := ⟨p, a.convex p, piece, left, dis⟩
  have u : Tiling G Q := ⟨q, b.convex q, piece', right, moved⟩
  have contacts := regular_tiling_contacts (f := f) t u (fun _ => rfl) a b ne
  rw [Fintype.card_fin] at contacts
  refine ⟨le, contacts, ?_⟩
  rintro rfl
  have lo := needs_three a.size b.size ne le
  have joints := t.joint_lower (by rw [Fintype.card_fin]; omega)
  have strict (win : Nat.gcd 4 n < W 4 n) : 4+n+6 < 4*k + W 4 n := by
    refine lt_of_le_of_ne le fun eq => ?_
    have h := (contacts win eq).2.2.1
    rw [show A 4 = 2 by decide] at h
    omega
  have h := A_cases b.size
  rw [W, show A 4 = 2 by decide, Nat.gcd_rec 4 n] at le strict
  rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with r|r|r|r <;>
    norm_num [r, Nat.gcd] at le strict ⊢ <;> omega

variable {ι : Type*} [Fintype ι] {P : ι → Set Plane}
    (ne : m ≠ n) (f : ι → RigidMotion)
    (seg : ∀ i, Filling.SegmentCover (frontier (P i)))
include ne f seg

theorem exact_components
    (left : (⋃ i, P i) = H) (right : (⋃ i, (f i).toEquiv '' P i) = G)
    (dis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (moved : Pairwise (fun i j =>
      Disjoint (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j)))) :
    4 ≤ ∑ i, Nat.card (ConnectedComponents (interior (P i))) :=
  regular_components p q a b ne f seg left right dis moved

theorem ae_components
    (left : (⋃ i, P i) =ᵐ[volume] H) (right : (⋃ i, (f i).toEquiv '' P i) =ᵐ[volume] G)
    (dis : Pairwise (fun i j => AEDisjoint volume (P i) (P j)))
    (moved : Pairwise (fun i j =>
      AEDisjoint volume ((f i).toEquiv '' P i) ((f j).toEquiv '' P j))) :
    4 ≤ ∑ i, Nat.card (ConnectedComponents (interior (core (P i)))) :=
  regular_components_ae p q a b f seg left right dis moved ne

#print axioms three
#print axioms many
#print axioms exact_components
#print axioms ae_components
#print axioms Filling.SegmentCover.minimal
end RegularPolygonPaper
