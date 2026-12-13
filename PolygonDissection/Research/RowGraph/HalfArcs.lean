import PolygonDissection.Research.RowGraph.JointCount
import PolygonDissection.Research.RowGraph.Triad
import PolygonDissection.Research.RowGraph.CornerCuts

/-! # A piece cannot contain the vertices of half of either rim -/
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

def U (a : ℝ) := vertex (-(radius 4 a)) (radius 4 a) 4

theorem corners (a : ℝ) :
    U a 0 = (0,0) ∧ U a 1 = (a,0) ∧ U a 2 = (a,a) ∧ U a 3 = (0,a) := by
  unfold U
  simp only [on_standard (by decide : 3 ≤ 4)]
  rw [show (3:Fin 4).val = 3 by rfl]
  norm_num [pt,Finset.sum_range_succ,Complex.I_sq]

theorem opposite_square (a : ℝ) (i : Fin 4) : sqDist (U a (i+2)) (U a i) = 2*a^2 := by
  obtain ⟨r,s,t,u⟩ := corners a
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl <;>
    simp only [sqDist,show (0:Fin 4)+2 = 2 by decide,show (1:Fin 4)+2 = 3 by decide,
      show (2:Fin 4)+2 = 0 by decide,show (3:Fin 4)+2 = 1 by decide,r,s,t,u] <;> ring

include D pos in
theorem square_index : Nonempty (RimIndex D.t (U a)) := by
  have nz : radius 4 a ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (forward_step (by decide))
  exact D.left.polygon_index _ nz (by decide) (by decide) (standard_four pos.le).symm

include D in
theorem hexagon_index : Nonempty (RimIndex D.s V) :=
  D.right.polygon_index D.s one_ne_zero (by decide) next_six rfl

include D eq
theorem no_diagonal {u : Fin 4} (h : U a u ∈ P k) (g : U a (u+2) ∈ P k) : False := by
  have p (x) (e : x ∈ P k) : (f k).toEquiv x ∈ hexagon :=
    D.right.piece_subset _ (by rw [← D.move]; exact Set.mem_image_of_mem _ e)
  have b := disk_diameter (p _ g) (p _ h)
  rw [(f k).preserves,opposite_square,norm_one] at b
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg (3:ℝ)]

theorem four (x : V i ∈ Q k) (y : V (i+1) ∈ Q k) (z : V (i+2) ∈ Q k)
    (w : V (i+3) ∈ Q k) : False := by
  rw [← D.move] at x y z w
  obtain ⟨p,hp,xp⟩ := x
  obtain ⟨q,hq,xq⟩ := y
  obtain ⟨r,hr,xr⟩ := z
  obtain ⟨s,hs,xs⟩ := w
  have sub := D.left.piece_subset k
  refine four_gap (area_limit eq) (sub hp) (sub hq) (sub hr) (sub hs) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [← (f k).preserves]; simp only [xp,xq,xr,xs]
  · exact short i
  · simpa only [add_assoc,show (1:Fin 6)+1 = 2 by decide] using short (i+1)
  · simpa only [add_assoc,show (2:Fin 6)+1 = 3 by decide] using short (i+2)
  · exact long i
  · simpa only [add_assoc,show (1:Fin 6)+2 = 3 by decide] using long (i+1)
  exact diam i

theorem square_meets (E : RimIndex D.t (U a)) (i : Fin 4) :
    i ∈ openCuts D.t D.ht E ∨ i+1 ∈ openCuts D.t D.ht E ∨
      i+1 ∈ vertexCuts (U a) (square a) P := by
  by_contra! h
  obtain ⟨k,_,p,q⟩ := D.left.uncut _ _ E h.1
  have r := D.left.extend_arc _ _ E h.2.1 h.2.2 q
  rw [add_assoc,show (1:Fin 4)+1 = 2 by decide] at r
  exact no_diagonal D eq p r

theorem hex_meets (E : RimIndex D.s V) (i : Fin 6) :
    i ∈ openCuts D.s D.hs E ∨ i+1 ∈ openCuts D.s D.hs E ∨ i+1 ∈ vertexCuts V hexagon Q ∨
      i+2 ∈ openCuts D.s D.hs E ∨ i+2 ∈ vertexCuts V hexagon Q := by
  by_contra! h
  obtain ⟨k,_,p,q⟩ := D.right.uncut _ _ E h.1
  have r := D.right.extend_arc _ _ E h.2.1 h.2.2.1 q
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at r
  have s := D.right.extend_arc _ _ E h.2.2.2.1 h.2.2.2.2 r
  rw [add_assoc,show (2:Fin 6)+1 = 3 by decide] at s
  exact four D eq p q r s

theorem two_square (E : RimIndex D.t (U a)) (two : (D.joints false).card = 2) :
    (openCuts D.t D.ht E).card = 2 ∧ ∀ i, i ∉ vertexCuts (U a) (square a) P := by
  refine D.left.only_open _ _ E ((D.contact_count false).trans two) 1 rfl (arc_count _ _ _ ?_)
  intro i
  simp only [sum_range_succ,sum_range_zero,Nat.cast_zero,add_zero,zero_add]
  rcases square_meets D eq E i with h|h|h <;> have g := cut_pos h <;> omega

theorem two_hex (E : RimIndex D.s V) (two : (D.joints true).card = 2) :
    (openCuts D.s D.hs E).card = 2 ∧ ∀ i, i ∉ vertexCuts V hexagon Q := by
  refine D.right.only_open _ _ E ((D.contact_count true).trans two) 2 rfl (arc_count _ _ _ ?_)
  intro i
  simp only [sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,add_zero,zero_add,
    add_assoc,show (1:Fin 6)+1 = 2 by decide]
  rcases hex_meets D eq E i with h|h|h|h|h <;> have g := cut_pos h <;> omega

theorem no_two_sides {b c : Fin 4} (ne : b ≠ c)
    (u : U a b ∈ P k) (v : U a (b+1) ∈ P k) (p : U a c ∈ P k) (q : U a (c+1) ∈ P k) :
    False := by
  rcases (show ∀ b c : Fin 4, b ≠ c → c+1 = b+2 ∨ c = b+2 ∨ c = b+1+2 by decide)
      b c ne with h|h|h
  · rw [h] at q
    exact no_diagonal D eq u q
  · rw [h] at p
    exact no_diagonal D eq u p
  rw [h] at p
  exact no_diagonal D eq v p

def Base (a : ℝ) (R : Set Plane) := ∃ b, U a b ∈ R ∧ U a (b+1) ∈ R

theorem square_starts (E : RimIndex D.t (U a)) :
    4 ≤ (openCuts D.t D.ht E).card + (univ.filter (fun i => Base a (P i))).card := by
  let S := openCuts D.t D.ht E
  let F := univ.filter (fun i => Base a (P i))
  have g (i : ↥Sᶜ) : ∃ k, U a i.val ∈ P k ∧ U a (i.val+1) ∈ P k := by
    obtain ⟨k,_,u,v⟩ := D.left.uncut _ _ E (mem_compl.mp i.property)
    exact ⟨k,u,v⟩
  choose r h using g
  have inj : Function.Injective r := by
    intro i j e
    by_contra ne
    have p := h i
    rw [e] at p
    exact no_two_sides D eq (mt Subtype.ext ne) p.1 p.2 (h j).1 (h j).2
  let v : ↥Sᶜ ↪ ↥F := ⟨fun i => ⟨r i,mem_filter.mpr ⟨mem_univ _,i.val,h i⟩⟩,
    fun _ _ e => inj (congrArg Subtype.val e)⟩
  have n := Fintype.card_le_of_embedding v
  rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin] at n
  exact Nat.sub_le_iff_le_add'.mp n

include pos three in
theorem square_mark : 0 < (splitSides D.t D.ht).card := by
  obtain ⟨E⟩ := square_index D pos
  have n := square_starts D eq E
  rw [open_count] at n
  have b := card_filter_le (s := (univ : Finset K)) (fun i => Base a (P i))
  rw [card_univ,three] at b
  omega

end
end PolygonDissection.Research.RowGraph.SquareHex
