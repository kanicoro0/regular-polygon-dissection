import PolygonDissection.Research.RowGraph.RightPorts

/-! # A self-return at a corner isolates it in any vertex tree -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))

local notation "R" => Side D.s
local notation "J" => nearEnd D.s D.hs

/-- The two ends in a class with opposite bits can be recovered
from their sites. This also handles coincident sites. -/
theorem cap_test {x y : D.V} {u v : D.Intervals}
    (a : (N).join (u,false) = (u,false)) (b : (N).join (v,true) = (v,true))
    (i : D.site (u,false) = x) (j : D.site (v,true) = y)
    (cl : (N).cut.cls (u,false) = (N).cut.cls (v,true))
    (d) (hd : (N).join d = d) :
    (N).cut.cls (u,false) = (N).cut.cls d ↔ D.site d = if d.2 then y else x := by
  subst x y
  let P : Leaf (N).join := ⟨_,a⟩
  let Q : Leaf (N).join := ⟨_,b⟩
  have ne : Q ≠ P := fun e => Bool.noConfusion
    (show true = false from congrArg (fun d : Leaf (N).join => d.val.2) e)
  have pair := (((N).cut.leaf_class P Q).mp cl).resolve_left ne
  constructor
  · intro e
    rcases ((N).cut.leaf_class P ⟨d,hd⟩).mp e with l|r
    · rw [show d = (u,false) from congrArg Subtype.val l]
      rfl
    rw [show d = (v,true) from congrArg Subtype.val (r.trans pair.symm)]
    rfl
  obtain ⟨z,(_|_)⟩ := d
  · intro e
    have t : z = u := (D.two_ends p _ (D.fixed_at_corner p _ _ a) false).unique
      ⟨hd,e⟩ ⟨a,rfl⟩
    rw [t]
  intro e
  have t : z = v := (D.two_ends p _ (D.fixed_at_corner p _ _ b) true).unique
    ⟨hd,e⟩ ⟨b,rfl⟩
  rw [t];exact cl

/-- A property of the corner sites that is also a property of
their cut classes is constant throughout a vertex tree. -/
theorem cap_constant {x y : D.V} (hx : x ∈ D.leftSet ∨ x ∈ D.rightSet)
    (hy : y ∈ D.leftSet ∨ y ∈ D.rightSet)
    {C} (tr : D.disk C) (i : D.cluster x = C) (j : D.cluster y = C)
    (col : F → Prop) (test : D.V → Prop)
    (ok : ∀ d, (N).join d = d → (col ((N).cut.cls d) ↔ test (D.site d))) :
    test x ↔ test y := by
  obtain ⟨u,⟨a,e⟩,_⟩ := D.two_ends p x hx false
  obtain ⟨v,⟨b,g⟩,_⟩ := D.two_ends p y hy false
  have q : col ((N).cut.cls (u,false)) = col ((N).cut.cls (v,false)) :=
    D.tree_paint p tr col (fun d z f h k => propext (by rw [ok d f,ok z h,k]))
      ((congrArg D.cluster e).trans i) ((congrArg D.cluster g).trans j)
  rw [← e,← g,← ok _ a,← ok _ b,q]

/-- If the two ports at a host corner already belong to one path,
the tree over this corner has no other host corner. -/
theorem isolated_cap {x : D.V} (hx : x ∈ D.leftSet ∨ x ∈ D.rightSet)
    (tr : D.disk (D.cluster x)) {u v : D.Intervals}
    (a : (N).join (u,false) = (u,false)) (b : (N).join (v,true) = (v,true))
    (i : D.site (u,false) = x) (j : D.site (v,true) = x)
    (cl : (N).cut.cls (u,false) = (N).cut.cls (v,true))
    {y : D.V} (hy : y ∈ D.leftSet ∨ y ∈ D.rightSet)
    (same : D.cluster y = D.cluster x) : y = x := by
  let col (c : F) := (N).cut.cls (u,false) = c
  have test (d) (hd : (N).join d = d) : col ((N).cut.cls d) ↔ D.site d = x := by
    simpa only [col,ite_self] using D.cap_test p a b i j cl d hd
  exact (D.cap_constant p hx hy tr rfl same col (· = x) test).mp rfl

def rightColour (s : R) := D.cluster (D.end₂ s false)

theorem colours (s : R) :
    (univ.filter (fun t => D.rightColour t = D.rightColour s)).card =
      D.sCount (D.rightColour s) := by
  apply card_bij (fun t _ => D.end₂ t false)
  · exact fun t h => mem_inter.mpr ⟨(D.cluster_iff _ _).mp (mem_filter.mp h).2,D.end₂_mem _ _⟩
  · exact fun _ _ _ _ h => D.end₂_inj h
  intro x m
  obtain ⟨t,rfl⟩ := D.end₂_all (mem_inter.mp m).2 false
  exact ⟨t,mem_filter.mpr ⟨mem_univ _,(D.cluster_iff _ _).mpr (mem_inter.mp m).1⟩,rfl⟩

theorem no_return {s t : R} (tr : D.disk (D.rightColour s)) (several : 1 < D.sCount (D.rightColour s))
    (cl : (N).cut.cls (D.rightPort s false) = (N).cut.cls (D.rightPort t true)) :
    D.end₂ s false ≠ D.end₂ t true := by
  intro e
  apply not_le_of_gt several
  apply card_le_one.mpr
  have one (x) (m : x ∈ (D.rightColour s).val ∩ D.rightSet) : x = D.end₂ s false :=
    D.isolated_cap p (.inr (D.end₂_mem s false)) tr (D.port_fixed p s false)
      (D.port_fixed p t true) rfl e.symm cl (.inr (mem_inter.mp m).2)
      ((D.cluster_iff _ _).mpr (mem_inter.mp m).1)
  exact fun x a y b => (one x a).trans (one y b).symm

end
end PolygonDissection.Research.RowGraph.Diagram
