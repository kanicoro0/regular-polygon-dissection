import PolygonDissection.Research.EndpointGeometry.Corners

/-! # The incident directed ray of an endpoint flag -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafCornerOccurrences LeafTrueRuns LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber LeafPairTransport LeafAngleDemand LeafRawTargetProfile
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s

def fromCorner (a : Corner D) (b : Bool) : Flag w := (atCorner w).symm (a,b)
def germ (f : Flag w) : O :=
  let c := atCorner w f
  if c.2 then w.data.rho.symm c.1.val else c.1.val

theorem germ_fromCorner (a : Corner D) (b : Bool) :
    germ w (fromCorner w a b) = (if b then w.data.rho.symm a.val else a.val) := by
  simp [germ,fromCorner]

theorem germ_start (f : Flag w) : w.data.start (germ w f) = foot w f := by
  rw [← corner_foot]; unfold germ
  cases e : atCorner w f with
  | mk a b =>
    cases b
    · rfl
    · exact (w.data.rho_start (w.data.rho.symm a.val)).symm.trans
        (congrArg w.data.start (w.data.rho.apply_symm_apply a.val))

def far (f : Flag w) := if f.2 then w.edges.p f.1 else w.edges.q f.1

theorem far_ne (f : Flag w) : foot w f ≠ far w f := by
  rcases f with ⟨a,b⟩; cases b
  · exact (w.edges.edge a).1
  · exact (w.edges.edge a).1.symm

theorem germ_ray (f : Flag w) : (vector (foot w f) (far w f)).arg = (ray D (germ w f)).arg := by
  rcases f with ⟨a,b⟩; cases b
  · exact first_ray w a
  · have eq : germ w (a,true) = w.data.twin (trueLast D a) := by
      apply w.data.rho.injective
      change w.data.rho (w.data.rho.symm (nextTrue D a).val) = w.data.phi (w.data.twin (w.data.twin _))
      rw [Equiv.apply_symm_apply,w.data.twin_involutive]; rfl
    rw [eq]; exact last_ray w a

def AllTrueAt (p : Plane) := ∀ d : O, w.data.start d = p → IsCorner w d

private theorem direct (h : RayUnique w) (a : Corner D) (all : AllTrueAt w (w.data.start a.val)) :
    (sectorPerm w h a).val = w.data.rho a.val := by
  classical
  change (nextSector w h a).val = _
  simp only [nextSector,dif_pos (all _ (w.data.rho_start a.val))]

theorem fullJoin_germ (h : RayUnique w) (f : Flag w) (all : AllTrueAt w (foot w f)) :
    germ w (fullJoin w h f) = germ w f := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (atCorner w).symm.surjective f
  have hp := corner_foot w ((atCorner w).symm (a,b))
  rw [Equiv.apply_symm_apply] at hp
  rw [← hp] at all
  change germ w (fullJoin w h (fromCorner w a b)) = germ w (fromCorner w a b)
  rw [germ_fromCorner]
  unfold fullJoin fromCorner
  rw [Equiv.apply_symm_apply]
  cases b
  · change germ w (fromCorner w (sectorPerm w h a) true) = a.val
    rw [germ_fromCorner,direct w h a all]; simp
  · let c := (sectorPerm w h).symm a
    have eq : sectorPerm w h c = a := (sectorPerm w h).apply_symm_apply a
    have hs : w.data.start c.val = w.data.start a.val := by
      rw [← eq]; exact (next_start w h c).symm
    change germ w (fromCorner w c false) = w.data.rho.symm a.val
    rw [germ_fromCorner]; simp only [Bool.false_eq_true,if_false]
    exact w.data.rho.eq_symm_apply.mpr ((direct w h c (hs ▸ all)).symm.trans (congrArg Subtype.val eq))

theorem germ_bit_injective {e f : Flag w} (hg : germ w e = germ w f)
    (hb : (atCorner w e).2 = (atCorner w f).2) : e = f := by
  apply (atCorner w).injective
  refine Prod.ext (Subtype.ext ?_) hb
  simp only [germ,hb] at hg
  cases bit : (atCorner w f).2 <;> simp only [bit,Bool.false_eq_true,if_false,if_true] at hg
  · exact hg
  · exact w.data.rho.symm.injective hg

theorem fullJoin_bit (h : RayUnique w) (f : Flag w) :
    (atCorner w (fullJoin w h f)).2 = !(atCorner w f).2 := by
  simp only [fullJoin,Equiv.apply_symm_apply]
  rcases atCorner w f with ⟨a,b⟩; cases b <;> rfl

/-- At a vertex without straight sectors the only other flag on the same
directed ray is the full mate. -/
theorem mate_of_germ (h : RayUnique w) {e f : Flag w} (he : e ≠ f)
    (all : AllTrueAt w (foot w e)) (hg : germ w e = germ w f) : fullJoin w h e = f := by
  apply germ_bit_injective w ((fullJoin_germ w h e all).trans hg)
  rw [fullJoin_bit]
  have hn : (atCorner w e).2 ≠ (atCorner w f).2 := fun hb => he (germ_bit_injective w hg hb)
  cases h₁ : (atCorner w e).2 <;> cases h₂ : (atCorner w f).2 <;> simp_all

/-- A marked corner with exterior angle greater than π has no flat pieces,
even when the corner is split. -/
theorem allTrue_of_reflex_exterior {C : Finset Plane} (prof : CornerProfile w C)
    (hc : ∀ i, IsClosed (Q i)) (hr : ∀ i, closure (interior (Q i)) = Q i)
    (hd : Pairwise (fun i k => Disjoint (interior (Q i)) (interior (Q k))))
    {p : Plane} (hp : p ∈ C)
    (large : ∀ e : Fiber D p, e.val.1 = none → Real.pi < sectorAngle D p e) : AllTrueAt w p := by
  classical
  letI := Fintype.ofFinite (Fiber D p)
  obtain ⟨u,hu,he⟩ := prof.cover p hp
  let e : Fiber D p := ⟨u,hu⟩
  intro d hs
  by_cases ext : d.1 = none
  · exact (prof.stop d ext).mpr (hs ▸ hp)
  · have ang := large e he
    have corner := retained_exterior_true D w.vertices w.size w.distinct w.boundary w.intersections
      w.exactParams w.vertex_mem p e ⟨d,hs⟩ he ext (w.sector_positive hc hr hd p)
      (w.sector_sum hc hr hd p (hs ▸ w.start_mem_vertices d)) ang.le (.inl ang)
    change LeafRigidCorners.trueCorner (Q d.1) (w.data.start d)
    rw [hs]; exact corner

end
end PolygonDissection.Research.EndpointGeometry
