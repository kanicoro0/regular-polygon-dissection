import PolygonDissection.Research.RowGraph.RimMeasures
import PolygonDissection.Research.RowGraph.ClusterPaths

/-! # Reading matched free intervals without a choice of scale

The same involution preserves the actual lengths and the two vertex
components in the order given by its reversal bit. A set of physical
sites closed under the matching is constant on each vertex tree.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
local notation "W" => D.wiring one_pos

abbrev paired := (W).swap

theorem paired_inv : Function.Involutive D.paired := (W).swap_inv
theorem paired_ne (i) : D.paired i ≠ i := (W).swap_ne i

theorem paired_span (i) : D.physicalLength (D.paired i) = D.physicalLength i := by
  have e := (W).iso i
  change (W).len (D.paired i) = (W).len i at e
  rw [D.wire_track,D.read_length one_pos,D.read_length one_pos,div_one,div_one] at e
  exact e

theorem span₁ (i) : D.physicalLength (.inl i) = span D.t i := rfl
theorem span₂ (i) : D.physicalLength (.inr i) = span D.s i := rfl

def hue (i : D.Intervals) (b : Bool) := D.cluster (D.site (i,b))

theorem paired_hue (i) (b) : D.hue (D.paired i) (xor b ((W).flip i)) = D.hue i b :=
  D.home_move one_pos (i,b)

theorem matched {i j} (e : D.paired i = j) (b c : Bool) :
    (D.hue i b = D.hue j c ∧ D.hue i (!b) = D.hue j (!c)) ∨
    (D.hue i b = D.hue j (!c) ∧ D.hue i (!b) = D.hue j c) := by
  have u := (D.paired_hue i b).symm
  have v := (D.paired_hue i (!b)).symm
  rw [e] at u v
  cases e' : (W).flip i <;> rw [e'] at u v <;> cases b <;> cases c <;> first
    | exact .inl ⟨u,v⟩
    | exact .inr ⟨u,v⟩

theorem paired_symm {i j} (e : D.paired i = j) : D.paired j = i := by rw [← e,D.paired_inv]

theorem propagate {C : D.Cluster} (tree : D.disk C) (P : D.V → Prop)
    (keep : ∀ i b, D.hue i b = C → P (D.site (i,b)) → P (D.site ((W).move (i,b))))
    {i j b c} (hi : D.hue i b = C) (hj : D.hue j c = C) (p : P (D.site (i,b))) :
    P (D.site (j,c)) := by
  let Q (x) := D.cluster x = C ∧ P x
  let color (d : D.Ports) := Q (D.vertex d.val)
  have step (d) (h : color d) : color (D.matePort d) := by
    obtain ⟨⟨i,b⟩,rfl⟩ := D.encode.surjective d
    rw [← D.wire_move one_pos]
    exact ⟨(D.paired_hue i b).trans h.1,keep i b h.1 h.2⟩
  have paint (d) : color (D.matePort d) = color d := by
    apply propext
    refine ⟨fun h => ?_,step d⟩
    have t := step _ h
    obtain ⟨x,rfl⟩ := D.encode.surjective d
    rwa [← D.wire_move one_pos,← D.wire_move one_pos,(W).move_inv] at t
  have turn (d) : color (D.localLink d) = color d := by
    apply congrArg Q
    exact Subtype.ext (J_vertex D.t D.s D.ht D.hs d)
  obtain ⟨r,rfl⟩ := D.cluster_onto C
  have e := D.tree_monochrome color paint turn (fun _ _ _ _ k => congrArg Q k)
    ((D.disk_iff r).mp tree) (x := D.encode (i,b)) (y := D.encode (j,c))
    ((mem_component _ _ _ _).mp ((D.cluster_iff _ _).mp hi))
    ((mem_component _ _ _ _).mp ((D.cluster_iff _ _).mp hj))
  have h : color (D.encode (j,c)) := e ▸ (show color (D.encode (i,b)) from ⟨hi,p⟩)
  exact h.2

/-- A path with ends on opposite hosts contains a direct match from
the first host to the second, even if it changes shore many times. -/
theorem cross_port {c : (W).cut.Class} (m : ((W).record c).Mixed) :
    ∃ i j b, D.paired (.inl i) = .inr j ∧ (W).cut.cls (.inl i,b) = c := by
  obtain ⟨u,hu,_,lu⟩ := ((W).visit_iff c false).mp m.1
  obtain ⟨v,hv,_,rv⟩ := ((W).visit_iff c true).mp m.2
  rw [D.wire_kind one_pos] at lu rv
  by_contra! no
  have keep (d) (h : (W).cut.cls d = c) : D.side (D.site d) = false := by
    have path := ((W).cut.cls_eq u d).mp (hu.trans h.symm)
    clear h
    induction path with
    | refl => exact lu
    | @tail w z r s ih =>
      rcases s with rfl|rfl
      · rcases w with ⟨i|i,b⟩
        · change D.side (D.site (D.paired (.inl i),xor b _)) = false
          cases e : D.paired (.inl i) with
          | inl _ => rfl
          | inr j => exact (no i j b e ((((W).cut.cls_eq _ _).mpr r).symm.trans hu)).elim
        exact Bool.noConfusion (show true = false from ih)
      change D.side (D.site ((W).join w)) = false
      rwa [D.site_join]
  exact Bool.noConfusion (rv.symm.trans (keep v hv))

/-- Two mixed paths of a vertex tree must meet different intervals on
the first host if no crossing interval has both ends in this tree. -/
theorem two_transfers {C : D.Cluster} (tree : D.disk C) (x : 0 < D.r C) (y : 0 < D.sCount C)
    (single : ∀ i j, D.paired (.inl i) = .inr j → ¬ ∀ b, D.hue (.inl i) b = C) :
    ∃ i k, i ≠ k ∧ (∃ j b, D.paired (.inl i) = .inr j ∧ D.hue (.inl i) b = C) ∧
      (∃ j b, D.paired (.inl k) = .inr j ∧ D.hue (.inl k) b = C) := by
  have two : 1 < D.crossing one_pos C := D.tree_two_crossings one_pos tree x y
  rw [crossing,atCluster,fibre] at two
  simp only [WalkData.crosses,sum_boole,Nat.cast_id] at two
  obtain ⟨c,d,hc,hd,ne⟩ := one_lt_card_iff.mp two
  simp only [mem_filter] at hc hd
  obtain ⟨i,j,b,p,r⟩ := D.cross_port hc.2
  obtain ⟨k,l,t,q,s⟩ := D.cross_port hd.2
  have u : D.hue (.inl i) b = C :=
    (congrArg (D.tag one_pos) r).trans hc.1.2
  have v : D.hue (.inl k) t = C :=
    (congrArg (D.tag one_pos) s).trans hd.1.2
  refine ⟨i,k,?_,⟨j,b,p,u⟩,⟨l,t,q,v⟩⟩
  rintro rfl
  have n : b ≠ t := fun e => ne (r.symm.trans (e.symm ▸ s))
  apply single i j p
  intro a
  cases a <;> cases b <;> cases t <;> first | exact u | exact v | contradiction

end
end PolygonDissection.Research.RowGraph.Diagram
