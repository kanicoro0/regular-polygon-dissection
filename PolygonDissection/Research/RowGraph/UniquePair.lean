import PolygonDissection.Research.RowGraph.ThreeElements
import PolygonDissection.Research.RowGraph.Arrival

/-! # Only one piece owns more than one whole hexagon side -/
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
open ProblemNormalization
variable {u v : Fin 3}

theorem same_segment_end {R : Set Plane} {p q : Plane} (e : trueEdge R x p)
    (d : trueEdge R x q) (m : p ∈ segment ℝ x y) (r : q ∈ segment ℝ x y) : p = q := by
  rw [segment_eq_image_lineMap] at m r
  obtain ⟨a,ha,rfl⟩ := m
  obtain ⟨b,hb,rfl⟩ := r
  rcases wbtw_or_wbtw_smul_vadd_of_nonneg x (y -ᵥ x) ha.1 hb.1 with h|h
  · exact (d.2.2.2.2 _ h.mem_segment e.2.2.1).resolve_left e.1.symm
  exact ((e.2.2.2.2 _ h.mem_segment d.2.2.1).resolve_left d.1.symm).symm

theorem arm_in (h : 1 ≤ a) (x y : Plane) : arm a x y ∈ segment ℝ x y := by
  rw [arm,mix_eq_smul]
  exact ⟨_,_,sub_nonneg.mpr (inv_le_one_of_one_le₀ h),
    inv_nonneg.mpr (by linarith),by ring,rfl⟩

theorem reindex {p q r i j : Fin 3} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (pi : p ≠ i) (pj : p ≠ j) (ij : i ≠ j) :
    (i = q ∧ j = r) ∨ (i = r ∧ j = q) := by
  rcases (three_exhaust (Fintype.card_fin 3) pq pr qr i).resolve_left pi.symm with h|h
  · exact .inl ⟨h,((three_exhaust (Fintype.card_fin 3) pq pr qr j).resolve_left pj.symm).resolve_left
      (fun e => ij (h.trans e.symm))⟩
  exact .inr ⟨h,((three_exhaust (Fintype.card_fin 3) pq pr qr j).resolve_left pj.symm).resolve_right
    (fun e => ij (h.trans e.symm))⟩

include D pos eq three
theorem not_mutual {b : K} (ne : t ≠ u)
    (e : trueEdge (P k) (T a t) (arm a (T a t) (T a u)))
    (d : trueEdge (P b) (T a u) (arm a (T a u) (T a t))) : False := by
  have reg := (triangle_regular pos).2.2
  have sm := small D eq
  have h := between_corners pos ne
  obtain ⟨p,q,r,_,m,f,g⟩ := D.left.arms D.t reg three sm D.count₁ h
  have hk := D.left.unsplit D.t reg three sm h.2.1 (ends (D.left.pieces k) e).1
    (ends (D.left.pieces p) f).1
  have hb := D.left.unsplit D.t reg three sm h.2.2.1 (ends (D.left.pieces b) d).1
    (ends (D.left.pieces q) g).2
  subst p q
  have lo : 1 ≤ a := by nlinarith
  have c := (same_segment_end e f (arm_in lo _ _) m).trans
    (same_segment_end d (RegularHull.reverse g) (arm_in lo _ _) (by rwa [segment_symm])).symm
  have l := congrArg (fun z => sqDist z (T a t)) c
  dsimp only [arm] at l
  rw [sqDist_mix_left,sqDist_mix_right,TargetCornerOwnership.corner_dist _ _ _ ne,
    TargetCornerOwnership.corner_dist _ _ _ ne.symm] at l
  have z : (a-1)^2 = 1 := by
    calc
      _ = (1-a⁻¹)^2 * a^2 := by field_simp
      _ = 1 := by rw [← l]; field_simp
  nlinarith

theorem unique_arrow {b : K} {p q r : Fin 3} (ne : k ≠ b)
    (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (one : Arrow a (P k) t u v) (two : Arrow a (P b) p q r) : False := by
  have tp : t ≠ p := by
    rintro rfl
    exact ne (D.left.unsplit D.t (triangle_regular pos).2.2 three (small D eq)
      ((triangle_corners pos _).mpr ⟨_,rfl⟩)
      (ends (D.left.pieces k) one.1).1 (ends (D.left.pieces b) two.1).1)
  have cases : (p = v ∧ ((q = t ∧ r = u) ∨ (q = u ∧ r = t))) ∨
      (t = r ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p))) ∨ (p = u ∧ q = t) := by
    by_cases h : p = v
    · subst p
      exact .inl ⟨rfl,reindex tv.symm uv.symm tu pq pr qr⟩
    by_cases g : t = r
    · subst r
      exact .inr (.inl ⟨rfl,reindex pr.symm qr.symm pq tu tv uv⟩)
    exact .inr (.inr ⟨((three_exhaust (Fintype.card_fin 3) tu tv uv p).resolve_left tp.symm).resolve_right h,
      (((three_exhaust (Fintype.card_fin 3) pq pr qr t).resolve_left tp).resolve_right g).symm⟩)
  rcases cases with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl⟩
  · exact arrow_collision D pos eq ne one (.inr two)
  · exact arrow_collision D pos eq ne one (.inl two)
  · exact arrow_collision D pos eq ne.symm two (.inr one)
  · exact arrow_collision D pos eq ne.symm two (.inl one)
  exact not_mutual D pos eq three tu one.1 two.1

theorem pair_arrow (n : i ≠ j) (x : Owns (Q k) i) (y : Owns (Q k) j) :
    ∃ t u v : Fin 3, t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ Arrow a (P k) t u v := by
  obtain ⟨t,h⟩ := assigned D pos eq three k
  obtain ⟨_,_,_,im,s⟩ := (pair_shape D pos eq three h n x y).2
  obtain ⟨u,v,m,o,r,g,_⟩ := to_arrow D pos eq three im s
  exact ⟨t,u,v,m,o,r,g⟩

theorem unique_pair {b : K} {r s : Fin 6}
    (n : i ≠ j) (x : Owns (Q k) i) (y : Owns (Q k) j)
    (m : r ≠ s) (z : Owns (Q b) r) (w : Owns (Q b) s) : k = b := by
  obtain ⟨_,_,_,p,q,t,u⟩ := pair_arrow D pos eq three n x y
  obtain ⟨_,_,_,f,g,h,v⟩ := pair_arrow D pos eq three m z w
  exact not_not.mp (fun h' => unique_arrow D pos eq three h' p q t f g h u v)

end
end PolygonDissection.Research.RowGraph.Hex
