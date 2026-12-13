import PolygonDissection.Research.RowGraph.WireActual

/-! # Projecting cuts and marked links to actual vertices -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open LeafPairTransport

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
variable (h : RayUnique w)
local notation "σ" => follow w h
open Equiv.Perm
local notation "F" => Loose w
local notation "Δ" => roll w h

include B

theorem fixed_bit (d : Leaf (localJoin w h)) :
    (fixedLabels w h (B.profile w) d).2 = !d.val.val.2 := by
  obtain ⟨⟨⟨_,b⟩,_⟩,_⟩ := d
  cases b <;> rfl

theorem fixed_corner (i : F) (b : Bool)
    (fix : localJoin w h (looseFlag w i b) = looseFlag w i b) :
    foot w (i.val,b) ∈ corners w := by
  let d : Leaf (localJoin w h) := ⟨_,fix⟩
  exact fixedLabels_point w h (B.profile w) d ▸ (fixedLabels w h (B.profile w) d).1.property

/-- At each original corner there is exactly one fixed port of each bit. -/
theorem fixed_each {a : Plane} (c : a ∈ corners w) (b : Bool) :
    ∃! i : F, localJoin w h (looseFlag w i b) = looseFlag w i b ∧ foot w (i.val,b) = a := by
  let g := fixedLabels w h (B.profile w)
  obtain ⟨⟨y,hy⟩,e⟩ := g.surjective (⟨a,c⟩,!b)
  obtain ⟨⟨i,t⟩,rfl⟩ := (looseFlags w).surjective y
  let x : Leaf (localJoin w h) := ⟨looseFlag w i t,hy⟩
  have et : (!t) = !b := (B.fixed_bit w h x).symm.trans (congrArg Prod.snd e)
  have ea : foot w (i.val,t) = a :=
    (fixedLabels_point w h (B.profile w) x).symm.trans
      (congrArg (fun z : ↥(corners w) × Bool => z.1.val) e)
  have tb : t = b := Bool.not_inj et
  subst t
  refine ⟨i,⟨hy,ea⟩,?_⟩
  rintro j ⟨hj,ej⟩
  let z : Leaf (localJoin w h) := ⟨looseFlag w j b,hj⟩
  have eq : z = x := g.injective ((show g z = (⟨a,c⟩,!b) from
    Prod.ext (Subtype.ext ((fixedLabels_point w h (B.profile w) z).trans ej))
      (B.fixed_bit w h z)).trans e.symm)
  exact congrArg (fun d => ((looseFlags w).symm d.val).1 : Leaf (localJoin w h) → F) eq

end Tiling

open LeafTreeSupport CornerDeletion
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

def site (d : D.Intervals × Bool) := D.vertex (D.encode d).val
theorem wire_kind (d : D.Intervals × Bool) :
    (N).kind d.1 = D.side (D.site d) := by
  rw [D.wire_track]
  exact (D.site_side L _ _).symm

theorem site_join (d) : D.site ((N).join d) = D.site d := by
  rw [site,D.wire_join]
  exact Subtype.ext (J_vertex D.t D.s D.ht D.hs (D.encode d))

theorem fix₁ (i : Loose D.t) (b) :
    (N).join (.inl i,b) = (.inl i,b) ↔
    localJoin D.t D.ht (looseFlag D.t i b) = looseFlag D.t i b := by
  let g := unpackShores D.t D.s D.ht D.hs
  rw [← D.encode.injective.eq_iff,D.wire_join,← g.injective.eq_iff]
  change g (g.symm ((g (D.encode _)).map _ _)) = _ ↔ _
  rw [Equiv.apply_symm_apply]
  have eq : g (D.encode (.inl i,b)) = .inl (looseFlag D.t i b) := g.apply_symm_apply (.inl (looseFlag D.t i b))
  rw [eq]
  simp only [Sum.map_inl,Sum.inl.injEq]

theorem fix₂ (i : Loose D.s) (b) :
    (N).join (.inr i,b) = (.inr i,b) ↔
    localJoin D.s D.hs (looseFlag D.s i b) = looseFlag D.s i b := by
  let g := unpackShores D.t D.s D.ht D.hs
  rw [← D.encode.injective.eq_iff,D.wire_join,← g.injective.eq_iff]
  change g (g.symm ((g (D.encode _)).map _ _)) = _ ↔ _
  rw [Equiv.apply_symm_apply]
  have eq : g (D.encode (.inr i,b)) = .inr (looseFlag D.s i b) := g.apply_symm_apply (.inr (looseFlag D.s i b))
  rw [eq]
  simp only [Sum.map_inr,Sum.inr.injEq]

theorem site₁ (i : Loose D.t) (b) :
    (D.site (.inl i,b)).val = (false,foot D.t (i.val,b)) := rfl

theorem site₂ (i : Loose D.s) (b) :
    (D.site (.inr i,b)).val = (true,foot D.s (i.val,b)) := rfl

theorem fixed_at_corner (i : D.Intervals) (b : Bool)
    (fix : (N).join (i,b) = (i,b)) :
    D.site (i,b) ∈ D.leftSet ∨ D.site (i,b) ∈ D.rightSet := by
  cases i with
  | inl x =>
    exact .inl ((D.mem_left _).mpr ⟨rfl,D.left.fixed_corner D.t D.ht x b ((D.fix₁ p x b).mp fix)⟩)
  | inr x =>
    exact .inr ((D.mem_right _).mpr ⟨rfl,D.right.fixed_corner D.s D.hs x b ((D.fix₂ p x b).mp fix)⟩)

theorem two_ends (v : D.V) (hv : v ∈ D.leftSet ∨ v ∈ D.rightSet) (b : Bool) :
    ∃! i, (N).join (i,b) = (i,b) ∧ D.site (i,b) = v := by
  rw [D.mem_left,D.mem_right] at hv
  rcases hv with ⟨e,c⟩|⟨e,c⟩
  · obtain ⟨i,⟨fi,hi⟩,un⟩ := D.left.fixed_each D.t D.ht c b
    refine ⟨.inl i,⟨(D.fix₁ p i b).mpr fi,D.ext_vertex e.symm hi⟩,?_⟩
    rintro (j|j) ⟨fj,ej⟩
    · exact congrArg Sum.inl (un j ⟨(D.fix₁ p _ _).mp fj,congrArg D.point ej⟩)
    exact Bool.noConfusion ((show true = D.side v from congrArg D.side ej).trans e)
  obtain ⟨i,⟨fi,hi⟩,un⟩ := D.right.fixed_each D.s D.hs c b
  refine ⟨.inr i,⟨(D.fix₂ p i b).mpr fi,D.ext_vertex e.symm hi⟩,?_⟩
  rintro (j|j) ⟨fj,ej⟩
  · exact Bool.noConfusion ((show false = D.side v from congrArg D.side ej).trans e)
  exact congrArg Sum.inr (un j ⟨(D.fix₂ p _ _).mp fj,congrArg D.point ej⟩)

theorem mark_left (i : Loose D.t) : (N).mark (.inl i) ↔ ¬Fold D.t D.ht i.val := by
  rw [D.wire_track,tracks,(Track.inl _ _).mark]
  exact D.axes₁.mark_iff p D.left i

theorem mark_right (i : Loose D.s) : (N).mark (.inr i) ↔ ¬Fold D.s D.hs i.val := by
  rw [D.wire_track,tracks,(Track.inr _ _).mark]
  exact D.axes₂.mark_iff p D.right i

theorem actual_mark (i : D.Intervals) (hi : (N).mark i) : D.site (i,true) ∈ D.marks := by
  cases i with
  | inl x =>
    exact (D.mark₁ _ rfl).mpr (D.left.through_mark D.t D.ht ((D.mark_left p x).mp hi))
  | inr x =>
    exact (D.mark₂ _ rfl).mpr (D.right.through_mark D.s D.hs ((D.mark_right p x).mp hi))

theorem single_mark (v : D.V) (hv : v ∈ D.marks) :
    ∃! i, (N).mark i ∧ D.site (i,true) = v := by
  cases e : D.side v
  · obtain ⟨i,⟨fi,hi⟩,un⟩ := D.left.mark_through D.t D.ht ((D.mark₁ v e).mp hv)
    refine ⟨.inl i,⟨(D.mark_left p i).mpr fi,D.ext_vertex e.symm hi⟩,?_⟩
    rintro (j|j) ⟨fj,ej⟩
    · exact congrArg Sum.inl (un j ⟨(D.mark_left p _).mp fj,congrArg D.point ej⟩)
    exact Bool.noConfusion ((show true = D.side v from congrArg D.side ej).trans e)
  obtain ⟨i,⟨fi,hi⟩,un⟩ := D.right.mark_through D.s D.hs ((D.mark₂ v e).mp hv)
  refine ⟨.inr i,⟨(D.mark_right p i).mpr fi,D.ext_vertex e.symm hi⟩,?_⟩
  rintro (j|j) ⟨fj,ej⟩
  · exact Bool.noConfusion ((show false = D.side v from congrArg D.side ej).trans e)
  exact congrArg Sum.inr (un j ⟨(D.mark_right p _).mp fj,congrArg D.point ej⟩)

end Diagram

end
end PolygonDissection.Research.RowGraph
