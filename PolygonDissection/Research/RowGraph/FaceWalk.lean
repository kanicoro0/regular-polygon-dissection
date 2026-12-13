import PolygonDissection.LeafTrueCycle
import PolygonDissection.Research.RowGraph.BoundaryValue

/-! # Cyclic order of the intrinsic corners on each face -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafRawPlacement LeafProjectedArea LeafCornerOccurrences
open LeafTrueRuns LeafTrueCycle LeafRigidCorners LeafTrueEdges
open Equiv Equiv.Perm
open scoped Classical
noncomputable section

/-- A property of the true sides of a single face propagates from
one side by the successor rule. This works for the exterior as well
as for an individual piece, after omission of all flat occurrences. -/
theorem face_induction {K : Type*} [Fintype K] {Q : Option K → Set Plane}
    (w : Raw Q) (i : Option K) {p : FaceStops w i → Prop}
    (step : ∀ s, p s → p (faceStep w i s)) {s} (seed : p s) (t) : p t := by
  let good (a : Corner w.data) := ∀ h : a.val.1 = i, p ⟨a,h⟩
  have forward (a : Corner w.data) (ha : good a) : good (nextTrue w.data a) := by
    intro h
    have g : a.val.1 = i := (nextTrue_owner w.data a).symm.trans h
    have d : faceStep w i ⟨a,g⟩ = ⟨nextTrue w.data a,h⟩ := Subtype.ext rfl
    rw [← d]
    exact step ⟨a,g⟩ (ha g)
  have init : good s.val := fun _ => seed
  have e : s.val.val.1 = t.val.val.1 := s.property.trans t.property.symm
  exact owner_propagate w.data good forward s.val t.val e init t.property

variable {K : Type*} [Fintype K] {Q : Option K → Set Plane}
    (w : Raw Q) (i : Option K)

open Finset in
/-- A proper nonempty collection of sides of a cyclic face
touches strictly more corners than it has sides. The labels of
the corners may live in any ambient incidence graph. -/
theorem face_incidence_lt {V : Type*} (a : FaceStops w i → V) (inj : Function.Injective a)
    {s : Finset (FaceStops w i)} {t : Finset V} (nonempty : s.Nonempty)
    (proper : s.card < Fintype.card (FaceStops w i))
    (both : ∀ u ∈ s, a u ∈ t ∧ a (faceStep w i u) ∈ t) :
    s.card < t.card := by
  by_contra! le
  have full : s.image a = t := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun u h => (both u h).1))
    (by rwa [card_image_of_injective _ inj])
  have step (u) (hu : u ∈ s) : faceStep w i u ∈ s := by
    have h := (both u hu).2
    rw [← full,mem_image] at h
    obtain ⟨v,hv,eq⟩ := h
    exact inj eq ▸ hv
  obtain ⟨u,h⟩ := nonempty
  have e : s = univ := eq_univ_of_forall (face_induction w i (p := (· ∈ s)) step h)
  rw [e,card_univ] at proper
  exact lt_irrefl _ proper

theorem face_cycle : (faceStep w i).IsCycleOn (↑(Finset.univ : Finset (FaceStops w i))) := by
  refine ⟨(faceStep w i).bijOn (fun _ => by simp),?_⟩
  intro x _ y _
  exact face_induction w i (p := fun u => (faceStep w i).SameCycle x u)
    (fun a h => sameCycle_apply_right.mpr h) (s := x) .rfl y

theorem face_edge (x : FaceStops w i) :
    trueEdge (Q i) (w.edges.p x.val) (w.edges.p (faceStep w i x).val) := by
  have e := w.edges.edge x.val
  rw [show w.edges.owner x.val = i from x.property] at e
  exact e

/-- The face cycle visits each intrinsic corner exactly once. -/
def face_corners : FaceStops w i ≃ {p // trueCorner (Q i) p} := by
  apply Equiv.ofBijective (fun x => ⟨w.edges.p x.val,(face_edge w i x).2.1⟩)
  constructor
  · intro x y e
    exact Subtype.ext (Subtype.ext (LeafRawBridge.raw_owner_start_injective w.data _ _
      (x.property.trans y.property.symm) (congrArg Subtype.val e)))
  rintro ⟨p,hp⟩
  obtain ⟨a,e⟩ := w.cornerEquivalence.surjective ⟨(i,p),hp⟩
  rw [w.corner_coordinates] at e
  have u := congrArg Subtype.val e
  exact ⟨⟨a,congrArg Prod.fst u⟩,Subtype.ext (congrArg Prod.snd u)⟩

theorem face_card :
    Fintype.card (FaceStops w i) = Nat.card {p // trueCorner (Q i) p} := by
  rw [← Nat.card_congr (face_corners w i),Nat.card_eq_fintype_card]

theorem face_ne (h : 3 ≤ Fintype.card (FaceStops w i)) (x : FaceStops w i) :
    w.edges.p (faceStep w i (faceStep w i x)).val ≠ w.edges.p x.val := by
  intro e
  have fix : ((faceStep w i)^2) x = x := by
    rw [pow_two,Perm.mul_apply]
    exact (face_corners w i).injective (Subtype.ext e)
  have k := ((face_cycle w i).pow_apply_eq (Finset.mem_univ x)).mp fix
  rw [Finset.card_univ] at k
  exact not_le_of_gt h (Nat.le_of_dvd (by decide) k)

end
end PolygonDissection.Research.RowGraph
