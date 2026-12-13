import PolygonDissection.Research.RowGraph.Cluster

/-! # The traffic over a physical vertex tree

A tree has a corner by the ordinary angle totals. Thus no component
of its completed local circuit can be closed already before capping.
If both shores occur, some path must change shore. The number of such
paths is even in each vertex component separately.
-/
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

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
open Finset

def disk (C : D.Cluster) : Prop := chi D.source C.val = 1
def r (C : D.Cluster) := (C.val ∩ D.leftSet).card
def sCount (C : D.Cluster) := (C.val ∩ D.rightSet).card
def eCount (C : D.Cluster) := (C.val ∩ D.marks).card
/-- At least one of the two shores has an original corner here. -/
def hit (C : D.Cluster) : Prop := 0 < D.r C + D.sCount C
/-- Both shores have an original corner in this component. -/
def mixed (C : D.Cluster) := 0 < D.r C ∧ 0 < D.sCount C
/-- Vertex separation. Row separation is `Wiring.Separated`. -/
def separate := ∀ C, ¬ D.mixed C

def crossing (C : D.Cluster) := D.atCluster p C WalkData.crosses
def returns (C : D.Cluster) := D.atCluster p C WalkData.odd

/-- Component form of `BipartiteAngles.angle_units`. Use no
hypothesis on a shore with no original corner in this component. -/
theorem component_units (C : D.Cluster) (d l r : ℤ)
    (left : ∀ x ∈ C.val ∩ D.leftSet, (d : ℝ) * (1 - D.turn x) = l)
    (right : ∀ x ∈ C.val ∩ D.rightSet, (d : ℝ) * (1 - D.turn x) = r) :
    ∃ t : ℤ, (D.r C : ℤ)*l - D.sCount C*r = d*(D.eCount C + 2*t) :=
  D.bipartite.angle_units C.val (D.cluster_closed C) d l r left right

theorem chi_le (C : D.Cluster) : chi D.source C.val ≤ 1 := by
  obtain ⟨x,rfl⟩ := D.cluster_onto C
  change chi _ (component D.source D.target x) ≤ _
  rw [chi_component]
  omega

theorem disk_iff (x : D.V) :
    D.disk (D.cluster x) ↔ rank D.source D.target x = 0 := by
  change chi _ (component D.source D.target x) = _ ↔ _
  rw [chi_component]
  omega

theorem disk_corners (C : D.Cluster) (tree : D.disk C) : 0 < D.r C + D.sCount C := by
  by_contra! zero
  obtain ⟨x,rfl⟩ := D.cluster_onto C
  have h := chi_nonpos_of_min_degree D.source D.target x (by
    intro y hy
    apply D.bipartite.ordinary_degree D.genuine
    · intro mem
      have pos : 0 < D.r (D.cluster x) := Finset.card_pos.mpr
        ⟨y,Finset.mem_inter.mpr ⟨hy,mem⟩⟩
      omega
    intro mem
    have pos : 0 < D.sCount (D.cluster x) := Finset.card_pos.mpr
      ⟨y,Finset.mem_inter.mpr ⟨hy,mem⟩⟩
    omega)
  rw [show chi _ (component D.source D.target x) = 1 from tree] at h
  omega

theorem tree_paint {C : D.Cluster} (tree : D.disk C) {B : Type*} (col : F → B)
    (caps : ∀ d e, (N).join d = d → (N).join e = e → D.site d = D.site e →
      col ((N).cut.cls d) = col ((N).cut.cls e))
    {c t : F} (hc : D.tag p c = C) (ht : D.tag p t = C) : col c = col t := by
  obtain ⟨x,rfl⟩ := D.cluster_onto C
  obtain ⟨i,rfl⟩ := (N).cut.cls_onto c
  obtain ⟨j,rfl⟩ := (N).cut.cls_onto t
  let color (a : D.Ports) := col ((N).cut.cls (D.encode.symm a))
  have unwrap (d) : color (D.encode d) = col ((N).cut.cls d) := by
    simp only [color,Equiv.symm_apply_apply]
  rw [← unwrap,← unwrap]
  apply D.tree_monochrome color _ _ _ ((D.disk_iff _).mp tree)
    ((mem_component _ _ _ _).mp ((D.tag_eq p i _).mp hc))
    ((mem_component _ _ _ _).mp ((D.tag_eq p j _).mp ht))
  · intro a
    obtain ⟨d,rfl⟩ := D.encode.surjective a
    rw [← D.wire_move p,unwrap,unwrap]
    exact congrArg col ((N).cut.cls_move d)
  · intro a
    obtain ⟨d,rfl⟩ := D.encode.surjective a
    rw [← D.wire_join p,unwrap,unwrap]
    exact congrArg col ((N).cut.cls_link d)
  intro a b
  obtain ⟨d,rfl⟩ := D.encode.surjective a
  obtain ⟨e,rfl⟩ := D.encode.surjective b
  rw [← D.wire_join p,← D.wire_join p,unwrap,unwrap]
  exact fun fd fe => caps d e (D.encode.injective fd) (D.encode.injective fe)

theorem has_visit (C : D.Cluster) (k : Bool) :
    (∃ c, D.tag p c = C ∧ 0 < ((N).record c).visits k) ↔
      0 < (C.val ∩ D.hostSet k).card := by
  rw [← fibre_pos (D.tag p) (fun c => ((N).record c).visits k)]
  change 0 < D.atCluster p C (fun z => z.visits k) ↔ _
  rw [D.site_visits]
  omega

theorem visits_left (C : D.Cluster) :
    (∃ c, D.tag p c = C ∧ 0 < ((N).record c).visits false) ↔ 0 < D.r C :=
  D.has_visit p C false

theorem visits_right (C : D.Cluster) :
    (∃ c, D.tag p c = C ∧ 0 < ((N).record c).visits true) ↔ 0 < D.sCount C :=
  D.has_visit p C true

/-- Some end on a tree is at an original corner. -/
theorem tree_visit {C : D.Cluster} (tree : D.disk C) :
    ∃ d, D.cluster (D.site d) = C ∧ (N).join d = d := by
  obtain ⟨k,hk⟩ : ∃ k, 0 < (C.val ∩ D.hostSet k).card := by
    rcases Nat.add_pos_iff_pos_or_pos.mp (D.disk_corners _ tree) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨c,hc,v⟩ := (D.has_visit p C k).mpr hk
  obtain ⟨d,rfl,h,_⟩ := ((N).visit_iff c k).mp v
  exact ⟨d,hc,h⟩

/-- Even a flag on a cancelled edge can be followed to a free end
when its vertex component is a tree. The colour “reaches a free end”
is unchanged at every physical turn and at every congruence. -/
theorem tree_trace (d : D.Slots) (tree : D.disk (D.cluster (D.vertex d))) :
    ∃ a : D.Ports, Reach D.congruent D.coincident d a.val := by
  let openPath (e) := ∃ a : D.Ports, Reach D.congruent D.coincident e a.val
  have free (a : D.Ports) : openPath a.val := ⟨a,.refl⟩
  have inv {x y} (h : Step D.congruent D.coincident x y) : openPath y = openPath x := by
    have rev := step_symmetric _ _ D.congruent_inv D.coincident_inv h
    exact propext ⟨fun ⟨a,e⟩ => ⟨a,e.head h⟩,fun ⟨a,e⟩ => ⟨a,e.head rev⟩⟩
  obtain ⟨u,trace,_⟩ := D.tree_visit one_pos tree
  have eq := D.tree_flags openPath (fun _ => inv (.inr rfl))
    (fun _ => propext (iff_of_true (free _) (free _)))
    (fun _ _ _ _ _ => propext (iff_of_true (free _) (free _)))
    (fun _ => inv (.inl rfl)) ((D.disk_iff _).mp tree)
    (x := d) .refl (y := (D.encode u).val)
    ((mem_component _ _ _ _).mp ((D.cluster_iff _ _).mp trace))
  exact eq.mpr (free _)


/-- An invariant of congruences and whole overlaps has its value on
any vertex tree determined by its values at the free ends on that tree. -/
theorem extend_tree_value {B : D.Cluster} (tree : D.disk B)
    {β : Type*} (g : D.Slots → β) (v : β)
    (iso : ∀ d, g (D.congruent d) = g d) (match' : ∀ d, g (D.coincident d) = g d)
    (rim : ∀ d, D.cluster (D.site d) = B → g (D.encode d).val = v)
    (d) (h : D.cluster (D.vertex d) = B) : g d = v := by
  obtain ⟨a,hr⟩ := D.tree_trace d (h.symm ▸ tree)
  obtain ⟨u,rfl⟩ := D.encode.surjective a
  rw [← reach_invariant _ _ g iso match' hr]
  exact rim u ((D.cluster_reach hr).trans h)

theorem tree_open (c : F) (tree : D.disk (D.tag p c)) : ¬ ((N).record c).Closed := by
  obtain ⟨d,ht,f⟩ := D.tree_visit p tree
  rw [D.tree_paint p tree (fun i => ((N).record i).Closed) _ (c := c) rfl
    (t := (N).cut.cls d) ht]
  · exact fun cl => ((N).is_closed _).mp cl d rfl f
  intro i j fi fj _
  apply propext
  simp only [Wiring.is_closed]
  exact ⟨fun a => (a i rfl fi).elim,fun b => (b j rfl fj).elim⟩

theorem no_corners_closed (c : F) (r0 : D.r (D.tag p c) = 0)
    (s0 : D.sCount (D.tag p c) = 0) : ((N).record c).Closed := by
  refine ⟨Nat.eq_zero_of_not_pos ?_,Nat.eq_zero_of_not_pos ?_⟩
  · exact fun t => Nat.ne_of_gt ((D.visits_left p _).mp ⟨c,rfl,t⟩) r0
  exact fun t => Nat.ne_of_gt ((D.visits_right p _).mp ⟨c,rfl,t⟩) s0

theorem cross_pos (C : D.Cluster) :
    0 < D.crossing p C ↔ ∃ c : F, D.tag p c = C ∧ ((N).record c).Mixed := by
  rw [crossing,atCluster,fibre_pos]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  simp only [WalkData.crosses]
  split <;> simp_all

theorem cross_corners {C : D.Cluster} (pos : 0 < D.crossing p C) :
    0 < D.r C ∧ 0 < D.sCount C := by
  obtain ⟨c,hc,m⟩ := (D.cross_pos p C).mp pos
  exact ⟨(D.visits_left p _).mp ⟨c,hc,m.1⟩,(D.visits_right p _).mp ⟨c,hc,m.2⟩⟩

theorem crossing_even (C : D.Cluster) : D.crossing p C % 2 = 0 := by
  have eq : D.atCluster p C (fun z => z.visits false) % 2 = D.crossing p C % 2 :=
    fibre_mod _ (fun c _ => WalkData.parity _ ((N).visit_count c))
  rw [D.site_visits] at eq
  omega

theorem tree_two_crossings {C : D.Cluster} (tree : D.disk C)
    (left : 0 < D.r C) (right : 0 < D.sCount C) : 2 ≤ D.crossing p C := by
  have even := D.crossing_even p C
  suffices 0 < D.crossing p C by omega
  rw [D.cross_pos]
  by_contra! pure
  let col (c : F) := D.tag p c = C ∧ 0 < ((N).record c).visits false
  have test (i) (hi : (N).join i = i) : col ((N).cut.cls i) ↔
      D.site i ∈ C.val ∧ D.side (D.site i) = false := by
    dsimp only [col]
    rw [D.tag_eq]
    apply and_congr_right
    intro belong
    have pos : 0 < ((N).record ((N).cut.cls i)).visits (D.side (D.site i)) :=
      ((N).visit_iff _ _).mpr ⟨i,rfl,hi,D.wire_kind p i⟩
    cases b : D.side (D.site i)
    · rw [b] at pos
      exact iff_of_true pos rfl
    rw [b] at pos
    exact iff_of_false (fun t => pure _ ((D.tag_eq p _ _).mpr belong) ⟨t,pos⟩) (by decide)
  obtain ⟨a,ha,va⟩ := (D.visits_left p _).mpr left
  obtain ⟨b,hb,vb⟩ := (D.visits_right p _).mpr right
  have e : col a = col b := D.tree_paint p tree col (by
    intro i j fi fj ij
    exact propext (by rw [test i fi,test j fj,ij])) ha hb
  exact pure b hb ⟨(show col b from e ▸ (show col a from ⟨ha,va⟩)).2,vb⟩

theorem marks_parity (C : D.Cluster) (pure : D.crossing p C = 0) :
    D.eCount C % 2 = D.returns p C % 2 := by
  change (C.val ∩ D.marks).card % 2 = _
  rw [← D.site_marks p]
  apply fibre_mod
  intro c hc
  have le : ((N).record c).crosses ≤ D.crossing p C :=
    in_fibre _ (fun t => ((N).record t).crosses) hc
  have := WalkData.odd_eq _ (Nat.eq_zero_of_le_zero (le.trans_eq pure))
  rw [this,Nat.mod_mod]

end Diagram

end
end PolygonDissection.Research.RowGraph
