import PolygonDissection.Research.RowGraph.ArcOwners
import PolygonDissection.Research.RowGraph.Strip

/-! # Both placements cannot have just two boundary changes -/
namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (square a) hexagon P Q f) (pos : 0 < a) (eq : 2*a^2 = 3*Real.sqrt 3)
    (three : Fintype.card K = 3)
variable {k : K} {i j : Fin 6}

open Tiling EndpointGeometry Finset

def normal (i : Fin 6) := V i + V (i+1)

theorem normal_sq (i : Fin 6) : dot (normal i) (normal i) = 3 := by
  have e := plus_one i
  have p := unit i
  have q := unit (i+1)
  simp only [normal,dot,Prod.fst_add,Prod.snd_add] at *
  linarith

theorem normal_opposite (i : Fin 6) : normal (i+3) = -normal i := by
  rw [normal,normal,show i+3+1 = i+1+3 by abel,minus,minus,neg_add]

theorem on_face {x : Plane} (m : x ∈ segment ℝ (V i) (V (i+1))) : dot (normal i) x = 3/2 := by
  obtain ⟨a,b,_,_,e,rfl⟩ := m
  have h : dot (normal i) (V i) = 3/2 ∧ dot (normal i) (V (i+1)) = 3/2 := by
    have f := plus_one i
    have p := unit i
    have q := unit (i+1)
    simp only [normal,dot,Prod.fst_add,Prod.snd_add] at *
    constructor <;> linarith
  rw [show dot (normal i) (a • V i + b • V (i+1)) =
      a * dot (normal i) (V i) + b * dot (normal i) (V (i+1)) by simp [dot];ring,h.1,h.2]
  linarith

theorem reached {R : Set Plane} (sub : R ⊆ hexagon)
    (meet : Contact R (V i) (V (i+1))) : ExposedTwice R (dot (normal i)) (3/2) := by
  obtain ⟨u,v,n,p,q,m,r⟩ := meet
  refine ⟨fun x hx => ?_,u,p,v,q,n,on_face m,on_face r⟩
  have neq : i ≠ i+1 := (show ∀ i : Fin 6, i ≠ i+1 by decide) i
  have h := adjacent_sum neq (sub hx)
  simp only [normal,dot,Prod.fst_add,Prod.snd_add] at h ⊢
  linarith

include D eq

theorem base_excludes (s : Base a (P k)) (h : Across (Q k) i) : False := by
  have p := transfer (f k) (D.move k) (reached (D.right.piece_subset k) h.1)
  have q := transfer (f k) (D.move k) (reached (D.right.piece_subset k) h.2)
  obtain ⟨v,m,fv⟩ := pull (f k) (normal i)
  rw [normal_opposite] at q
  have op (p : Plane) : dot (-normal i) p = -dot (normal i) p := by simp [dot];ring
  have h : (fun x => dot (normal i) ((f k).toEquiv x)) =
      fun x => dot v x + dot (normal i) ((f k).toEquiv 0) := funext fv
  have r : (fun x => dot (-normal i) ((f k).toEquiv x)) =
      fun x => -(dot v x + dot (normal i) ((f k).toEquiv 0)) := by
    funext x
    exact (op _).trans (congrArg Neg.neg (fv x))
  rw [h] at p
  rw [r] at q
  exact strip (D.left.piece_subset k) s (by linarith [area_limit eq]) v
    (m.trans (normal_sq i)) _ p q

include pos three in
theorem joint_gap : 5 ≤ (D.joints false).card + (D.joints true).card := by
  have l := (D.left.joint_lower (by omega)).trans_eq (D.contact_count false)
  have r := (D.right.joint_lower (by omega)).trans_eq (D.contact_count true)
  by_contra! h
  obtain ⟨_,_,s,g⟩ := shared D pos eq three (by omega) (by omega)
  exact base_excludes D eq s g

end
end PolygonDissection.Research.RowGraph.SquareHex
