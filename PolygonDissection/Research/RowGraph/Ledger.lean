import PolygonDissection.Research.RowGraph.Diagram

/-! # Vertex and mark counts on the actual owner-labelled graph -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealAngleFiber LeafVDAngleBalance LeafRealPieces LeafVertexProjection
open LeafTreeSupport CornerDeletion
open scoped BigOperators
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)


theorem ext_vertex {x y : D.V} (b : D.side x = D.side y) (p : D.point x = D.point y) : x = y :=
  Subtype.ext (Prod.ext b p)

theorem left_count : D.leftSet.card = (Tiling.corners D.t).card := by
  apply Finset.card_bij (fun x _ => D.point x)
  · exact fun x a => ((D.mem_left x).mp a).2
  · exact fun x a y b eq => D.ext_vertex
      (((D.mem_left x).mp a).1.trans ((D.mem_left y).mp b).1.symm) eq
  intro p hp
  obtain ⟨x,e⟩ := D.exists₁ (D.left.active_corner D.t hp)
  have a : D.point x = p := congrArg Prod.snd e
  exact ⟨x,(D.mem_left x).mpr ⟨congrArg Prod.fst e,a.symm ▸ hp⟩,a⟩

theorem right_count : D.rightSet.card = (Tiling.corners D.s).card := by
  apply Finset.card_bij (fun x _ => D.point x)
  · exact fun x a => ((D.mem_right x).mp a).2
  · exact fun x a y b eq => D.ext_vertex
      (((D.mem_right x).mp a).1.trans ((D.mem_right y).mp b).1.symm) eq
  intro p hp
  obtain ⟨x,e⟩ := D.exists₂ (D.right.active_corner D.s hp)
  have a : D.point x = p := congrArg Prod.snd e
  exact ⟨x,(D.mem_right x).mpr ⟨congrArg Prod.fst e,a.symm ▸ hp⟩,a⟩

theorem count (Z : Finset D.V) (R S : Finset Plane)
    (l : ∀ p ∈ R, Tiling.Active D.t p)
    (r : ∀ p ∈ S, Tiling.Active D.s p)
    (e : ∀ x, D.side x = false → (x ∈ Z ↔ D.point x ∈ R))
    (g : ∀ x, D.side x = true → (x ∈ Z ↔ D.point x ∈ S)) :
    Z.card = R.card + S.card := by
  rw [← Finset.filter_card_add_filter_neg_card_eq_card (s := Z) (fun x => D.side x = false)]
  congr 1
  · apply Finset.card_bij (fun x _ => D.point x)
    · intro x a
      obtain ⟨z,b⟩ := Finset.mem_filter.mp a
      exact (e _ b).mp z
    · intro x a y b
      exact D.ext_vertex ((Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm)
    intro p hp
    obtain ⟨x,hx⟩ := D.exists₁ (l p hp)
    have a : D.point x = p := congrArg Prod.snd hx
    have b : D.side x = false := congrArg Prod.fst hx
    exact ⟨x,Finset.mem_filter.mpr ⟨(e _ b).mpr (a.symm ▸ hp),b⟩,a⟩
  apply Finset.card_bij (fun x _ => D.point x)
  · intro x a
    obtain ⟨z,b⟩ := Finset.mem_filter.mp a
    exact (g _ (Bool.eq_true_of_not_eq_false b)).mp z
  · intro x a y b
    exact D.ext_vertex ((Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp a).2).trans
      (Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp b).2).symm)
  intro p hp
  obtain ⟨x,hx⟩ := D.exists₂ (r p hp)
  have a : D.point x = p := congrArg Prod.snd hx
  have b : D.side x = true := congrArg Prod.fst hx
  exact ⟨x,Finset.mem_filter.mpr ⟨(g _ b).mpr (a.symm ▸ hp),by rw [b]; decide⟩,a⟩

theorem vertex_count :
    Fintype.card D.V = (Tiling.places D.t).card + (Tiling.places D.s).card := by
  rw [← Finset.card_univ]
  exact D.count _ _ _ (fun _ => (Tiling.mem_places D.t).mp)
    (fun _ => (Tiling.mem_places D.s).mp)
    (fun x b => iff_of_true (Finset.mem_univ _) ((Tiling.mem_places D.t).mpr (D.active₁ x b)))
    (fun x b => iff_of_true (Finset.mem_univ _) ((Tiling.mem_places D.s).mpr (D.active₂ x b)))

theorem mark_count :
    D.marks.card = (Tiling.marks D.t).card + (Tiling.marks D.s).card :=
  D.count _ _ _ (fun _ m => ((Tiling.mem_marks D.t).mp m).1)
    (fun _ m => ((Tiling.mem_marks D.s).mp m).1)
    (fun x b => (D.mark₁ x b).trans (Tiling.mem_marks D.t).symm)
    (fun x b => (D.mark₂ x b).trans (Tiling.mem_marks D.s).symm)

theorem edges₁ : Nat.card (IntrinsicCorner P) = Fintype.card D.E :=
  (Nat.card_congr D.leftCorner.symm).trans Nat.card_eq_fintype_card
theorem edges₂ : Nat.card (IntrinsicCorner Q) = Fintype.card D.E :=
  (Nat.card_congr D.rightCorner.symm).trans Nat.card_eq_fintype_card

/-- No regularity, trigonometric sum or irrationality assumption. -/
theorem euler_marks :
    2 * CornerDeletion.euler D.V D.E - D.marks.card =
      (D.leftSet.card : ℤ) + D.rightSet.card + 4 - 4 * Fintype.card K := by
  have l := D.left.euler D.t D.count₁
  have r := D.right.euler D.s D.count₂
  rw [D.edges₁] at l
  rw [D.edges₂] at r
  rw [D.mark_count,CornerDeletion.euler,D.vertex_count,D.left_count,D.right_count]
  omega

end Diagram

end
end PolygonDissection.Research.RowGraph
