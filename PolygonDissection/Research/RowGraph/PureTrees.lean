import PolygonDissection.Research.RowGraph.TreeLattice
import PolygonDissection.Research.RowGraph.JointBudget

/-! # The hexagonal branch and the square path -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent


open LeafTreeSupport LeafComponentRestriction LeafRigidCorners
open scoped Real

local notation "deg" => degree D.source D.target
local notation "mass" => angleSum D.source D.target D.angle
local notation "inc" => incident D.source D.target

variable {B : D.Cluster} (tree : D.disk B)

variable (b : Equiangular G 6) (r : D.r B = 0) (clean : D.eCount B = 0)
include b r clean

theorem hex_mass {x} (h : x ∈ B.val) :
    mass x = if x ∈ D.rightSet then 2/3 else 2 := by
  have nl : x ∉ D.leftSet := fun l =>
    Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨h,l⟩⟩) r
  split
  · next y => rw [D.bipartite.corner x (.inr y),D.right_turn b x y];norm_num
  next y =>
    exact (D.bipartite.other x nl y).resolve_left (fun j =>
      Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨h,(D.mem_marks _).mpr ⟨nl,y,j⟩⟩⟩) clean)

include tree

/-- An unmarked hexagon triple has exactly one unit of surplus
on the other shore. No bound on the number of owners is needed. -/
theorem hex_branch (s : D.sCount B = 3) :
    ∃ x ∈ B.val, D.side x = false ∧ 3 ≤ deg x := by
  have eq := D.pure_surplus B true false (D.right_turn b) r
  unfold disk at tree
  change (B.val ∩ D.rightSet).card = 3 at s
  rw [tree,clean] at eq
  norm_num [hostSet,s] at eq
  by_contra! no
  have neg : ∑ x ∈ B.val, D.surplus false x ≤ 0 := by
    apply sum_nonpos
    intro x m
    have nl : x ∉ D.leftSet := fun y =>
      Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨m,y⟩⟩) r
    have nm : x ∉ D.marks := fun y =>
      Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨m,y⟩⟩) clean
    rw [surplus,shoreSurplus]
    split
    · next h =>
      have nr : x ∉ D.rightSet := fun y =>
        Bool.noConfusion (h.symm.trans ((D.mem_right _).mp y).1)
      rw [if_neg (not_or.mpr ⟨nl,not_or.mpr ⟨nr,nm⟩⟩)]
      have := no x m h
      omega
    exact le_rfl
  have one : (∑ x ∈ B.val, D.surplus false x : ℤ) = 1 := by exact_mod_cast eq
  omega

theorem hex_angles {x} (h : x ∈ B.val) (side : D.side x = false) (fork : 3 ≤ deg x) :
    mass x = 2 ∧ ∀ e, inc x e → D.angle e = 2/3 := by
  have off : x ∉ D.rightSet := fun y => Bool.noConfusion
    (side.symm.trans ((D.mem_right _).mp y).1)
  have full := D.hex_mass b r clean h
  rw [if_neg off] at full
  have local' (z) (m : z ∈ B.val) : ∃ n : ℤ, mass z = n * (2/3) := by
    rw [D.hex_mass b r clean m]
    split
    · exact ⟨1,by norm_num⟩
    exact ⟨3,by norm_num⟩
  have lo (e) (i : inc x e) : 2/3 ≤ D.angle e := by
    obtain ⟨n,t⟩ := D.angle_lattice tree local' h i
    have p : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith [D.angle_pos e])
    have q : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
    linarith
  obtain ⟨l,u⟩ := D.angle_floor lo
  have m : (3:ℝ) ≤ deg x := by exact_mod_cast fork
  exact ⟨full,u (by linarith)⟩

omit b r clean

/-- Only the original corners in this component, on either shore,
are required to be right angles. -/
def RightAngled (C : D.Cluster) :=
  ∀ y ∈ C.val, y ∈ D.leftSet ∨ y ∈ D.rightSet → D.turn y = 1/2

variable (rt : D.RightAngled B)
include rt

theorem quarter_angles {x} (hx : x ∈ B.val) (e) (i : inc x e) :
    D.angle e = 1/2 ∨ D.angle e = 3/2 := by
  have local' (y) (m : y ∈ B.val) : ∃ z : ℤ, mass y = z * (1/2) := by
    by_cases f : y ∈ D.leftSet ∨ y ∈ D.rightSet
    · exact ⟨1,by rw [D.bipartite.corner _ f,rt y m f];norm_num⟩
    rcases D.bipartite.other _ (not_or.mp f).1 (not_or.mp f).2 with j|j
    · exact ⟨2,by rw [j];norm_num⟩
    exact ⟨4,by rw [j];norm_num⟩
  obtain ⟨z,h⟩ := D.angle_lattice tree local' hx i
  have p : 0 < z := by exact_mod_cast (show (0:ℝ) < z by linarith [D.angle_pos e])
  have q : z < 4 := by exact_mod_cast (show (z:ℝ) < 4 by linarith [D.angle_limit e])
  interval_cases z
  · left; norm_num at h ⊢;linarith
  · exact ((D.genuine e).1 (by norm_num at h;linarith)).elim
  right;norm_num at h ⊢;linarith

/-- A tree with only right-angled host corners has valences 1, 2 and 4.
All leaves are original corners. The statement allows any finite
number of owners. -/
theorem quarter_valence {x} (h : x ∈ B.val) :
    deg x + (if x ∈ D.leftSet ∪ D.rightSet then 1 else 0) =
      2 + if deg x = 4 then 2 else 0 := by
  obtain ⟨k,u⟩ := D.quarter_count (D.quarter_angles tree rt h)
  have p := D.bipartite.valence_pos x
  by_cases f : x ∈ D.leftSet ∪ D.rightSet
  · rw [D.bipartite.corner _ (mem_union.mp f),rt x h (mem_union.mp f)] at u
    have small : deg x + 2*k = 1 := by
      apply Nat.cast_injective (R := ℝ)
      rw [← u]
      norm_num
    rw [if_pos f]
    split <;> omega
  obtain ⟨l,r⟩ := not_or.mp (mt mem_union.mpr f)
  have even : deg x + 2*k = 2 ∨ deg x + 2*k = 4 := by
    rcases D.bipartite.other x l r with t|t
    · left; apply Nat.cast_injective (R := ℝ); rw [← u,t]; norm_num
    right; apply Nat.cast_injective (R := ℝ); rw [← u,t]; norm_num
  rw [if_neg f]
  split <;> omega

/-- Each four-valent site contributes two extra leaves, counted
on the two shores together. -/
theorem right_angle_count :
    D.r B + D.sCount B = 2 + 2 * (B.val.filter fun x => deg x = 4).card := by
  have all := sum_congr (s₁ := B.val) rfl (fun _ h => D.quarter_valence tree rt h)
  rw [sum_add_distrib,degree_total D.source D.target B.val (D.cluster_closed B),
    sum_boole,filter_mem_eq_inter,Nat.cast_id,sum_add_distrib,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at all
  have dis : Disjoint (B.val ∩ D.leftSet) (B.val ∩ D.rightSet) := by
    refine disjoint_left.mpr fun x l r => ?_
    exact Bool.noConfusion (((D.mem_left x).mp (mem_inter.mp l).2).1.symm.trans
      ((D.mem_right x).mp (mem_inter.mp r).2).1)
  rw [inter_union_distrib_left,card_union_of_disjoint dis] at all
  unfold disk chi at tree
  unfold r sCount
  omega

omit tree rt in
theorem rightAngled_of_rectangle (a : Equiangular H 4) (s : D.sCount B = 0) :
    D.RightAngled B := by
  rintro y m (l|r)
  · rw [D.left_turn a y l]; norm_num
  exact (Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨m,r⟩⟩) s).elim

omit rt
variable (a : Equiangular H 4) (s : D.sCount B = 0)
include a s

theorem square_path (cap : Fintype.card K ≤ 3) : D.r B = 2 := by
  have no (x) (_ : x ∈ B.val) : deg x ≠ 4 := by have := D.owners_bound x; omega
  have h := D.right_angle_count tree (D.rightAngled_of_rectangle a s)
  rwa [s,add_zero,filter_eq_empty_iff.mpr no,card_empty,mul_zero,add_zero] at h

end
end PolygonDissection.Research.RowGraph.Diagram
