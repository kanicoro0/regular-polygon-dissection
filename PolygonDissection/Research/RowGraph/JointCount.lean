import PolygonDissection.Research.RowGraph.RimContact
import PolygonDissection.Research.RowGraph.ClusterPaths

/-! # Counting shared rim points on the actual vertex graph

All pieces at a joint have genuine corners. Their occurrences give
distinct edges incident with the same physical vertex.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafTreeSupport LeafRigidCorners LeafCornerOccurrences

def joints (k : Bool) := univ.filter fun x : D.V =>
  D.side x = k ∧ (if k then Joint G Q (D.point x) else Joint H P (D.point x))

theorem mem_joints (x) (k) : x ∈ D.joints k ↔
    D.side x = k ∧ (if k then Joint G Q (D.point x) else Joint H P (D.point x)) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem contact_image (k) : D.point '' (D.joints k : Set D.V) =
    (if k then {p | Joint G Q p} else {p | Joint H P p}) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    cases k <;> exact ((D.mem_joints _ _).mp hx).2
  cases k
  · intro h
    obtain ⟨x,e⟩ := D.exists₁ (D.left.joint_active D.t h)
    have p : D.point x = z := congrArg Prod.snd e
    exact ⟨x,(D.mem_joints _ _).mpr ⟨congrArg Prod.fst e,p.symm ▸ (show Joint H P z from h)⟩,p⟩
  intro h
  obtain ⟨x,e⟩ := D.exists₂ (D.right.joint_active D.s h)
  have p : D.point x = z := congrArg Prod.snd e
  exact ⟨x,(D.mem_joints _ _).mpr ⟨congrArg Prod.fst e,p.symm ▸ (show Joint G Q z from h)⟩,p⟩

theorem contact_count (k) :
    (if k then {p | Joint G Q p} else {p | Joint H P p}).ncard = (D.joints k).card := by
  rw [← D.contact_image,Set.ncard_image_of_injOn]
  · simp
  exact fun x hx y hy e => D.ext_vertex (((D.mem_joints _ _).mp hx).1.trans
    ((D.mem_joints _ _).mp hy).1.symm) e

include D in
theorem contact_finite (k : Bool) :
    (if k then {p | Joint G Q p} else {p | Joint H P p}).Finite := by
  rw [← D.contact_image]
  exact (D.joints k).finite_toSet.image _

theorem degree_at_joint {R : K → Set Plane} (x : D.V) (e : D.E ≃ IntrinsicCorner R)
    (atX : ∀ i, incident D.source D.target x i ↔ (e i).val.2 = D.point x)
    (h : ∃ i j, i ≠ j ∧ trueCorner (R i) (D.point x) ∧ trueCorner (R j) (D.point x)) :
    2 ≤ degree D.source D.target x := by
  obtain ⟨i,j,n,hi,hj⟩ := h
  obtain ⟨u,hu⟩ := e.surjective ⟨(i,_),hi⟩
  obtain ⟨v,hv⟩ := e.surjective ⟨(j,_),hj⟩
  have iu := (atX u).mpr (by rw [hu])
  have iv := (atX v).mpr (by rw [hv])
  have pos := degree_pos _ _ iu
  by_contra! small
  have eq := degree_one_unique D.source D.target (by omega) iu iv
  exact n (congrArg (fun y => y.val.1) (hu.symm.trans ((congrArg e eq).trans hv)))

theorem joint_degree {x : D.V} {k : Bool} (hx : x ∈ D.joints k) :
    2 ≤ degree D.source D.target x := by
  cases k
  · obtain ⟨s,h⟩ := (D.mem_joints _ _).mp hx
    change Joint H P (D.point x) at h
    obtain ⟨i,j,n,hi,hj⟩ := h.2
    exact D.degree_at_joint x D.leftCorner (D.source_iff x s)
      ⟨i,j,n,D.left.joint_true D.t h i hi,D.left.joint_true D.t h j hj⟩
  obtain ⟨s,h⟩ := (D.mem_joints _ _).mp hx
  change Joint G Q (D.point x) at h
  obtain ⟨i,j,n,hi,hj⟩ := h.2
  exact D.degree_at_joint x D.rightCorner (D.target_iff x s)
    ⟨i,j,n,D.right.joint_true D.s h i hi,D.right.joint_true D.s h j hj⟩

theorem joint_type {x : D.V} {k : Bool} (hx : x ∈ D.joints k) :
    x ∈ D.hostSet k ∨ x ∈ D.marks := by
  obtain ⟨s,h⟩ := (D.mem_joints _ _).mp hx
  cases k
  · change Joint H P (D.point x) at h
    by_cases c : D.point x ∈ Tiling.corners D.t
    · exact .inl ((D.mem_left x).mpr ⟨s,c⟩)
    exact .inr ((D.mark₁ x s).mpr (D.left.exterior_mark D.t h.1 (D.active₁ x s) c))
  change Joint G Q (D.point x) at h
  by_cases c : D.point x ∈ Tiling.corners D.s
  · exact .inl ((D.mem_right x).mpr ⟨s,c⟩)
  exact .inr ((D.mark₂ x s).mpr (D.right.exterior_mark D.s h.1 (D.active₂ x s) c))

end
end PolygonDissection.Research.RowGraph.Diagram
