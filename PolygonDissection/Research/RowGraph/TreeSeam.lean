import PolygonDissection.Research.RowGraph.SideSites

/-! # Vertex trees cannot trap just the two ends of an open joint -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
local notation "W" => D.wiring one_pos

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs

variable (ht : (splitSides D.t D.ht).card = (Tiling.marks D.t).card)
    (hs : (splitSides D.s D.hs).card = (Tiling.marks D.s).card)

theorem in_left {C : D.Cluster} : 0 < D.r C ↔ ∃ s, D.cluster (D.end₁ s false) = C := by
  constructor
  · intro h
    obtain ⟨x,m⟩ := card_pos.mp h
    obtain ⟨s,rfl⟩ := D.end₁_all (mem_inter.mp m).2 false
    exact ⟨s,(D.cluster_iff _ _).mpr (mem_inter.mp m).1⟩
  rintro ⟨s,h⟩
  exact card_pos.mpr ⟨_,mem_inter.mpr ⟨(D.cluster_iff _ _).mp h,D.end₁_mem s _⟩⟩

theorem in_right {C : D.Cluster} : 0 < D.sCount C ↔ ∃ s, D.cluster (D.end₂ s false) = C := by
  constructor
  · intro h
    obtain ⟨x,m⟩ := card_pos.mp h
    obtain ⟨s,rfl⟩ := D.end₂_all (mem_inter.mp m).2 false
    exact ⟨s,(D.cluster_iff _ _).mpr (mem_inter.mp m).1⟩
  rintro ⟨s,h⟩
  exact card_pos.mpr ⟨_,mem_inter.mpr ⟨(D.cluster_iff _ _).mp h,D.end₂_mem s _⟩⟩

theorem escape {i b} (tree : D.disk (D.hue i b)) (m : D.site (i,b) ∈ D.marks) :
    ∃ j c, D.site (j,c) = D.site (i,b) ∧
      D.site ((W).move (j,c)) ≠ D.site (i,b) := by
  by_contra! no
  have h (j c) (mem : D.hue j c = D.hue i b) : D.site (j,c) = D.site (i,b) :=
    D.propagate tree (fun v => v = D.site (i,b)) (fun k t _ => no k t)
      (i := i) (b := b) rfl mem rfl
  rcases Nat.add_pos_iff_pos_or_pos.mp (D.disk_corners _ tree) with u|u
  · obtain ⟨s,t⟩ := D.in_left.mp u
    exact ((D.mem_marks _).mp m).1 ((h (.inl (I s false)) false t) ▸ D.end₁_mem s false)
  obtain ⟨s,t⟩ := D.in_right.mp u
  exact ((D.mem_marks _).mp m).2.1 ((h (.inr (J₀ s false)) false t) ▸ D.end₂_mem s false)

include ht in
theorem mid_hue₁
    {s : L} (p : s ∈ splitSides D.t D.ht) (b) :
    D.hue (.inl (I s b)) (!b) = D.cluster (D.mid₁ s) :=
  congrArg D.cluster (D.mid₁_site ht p b)

include hs in
theorem mid_hue₂ {s : R} (p : s ∈ splitSides D.s D.hs) (b) :
    D.hue (.inr (J₀ s b)) (!b) = D.cluster (D.mid₂ s) :=
  congrArg D.cluster (D.mid₂_site hs p b)

/-- When the two intervals incident to a site are paired with one
another, reversal would seal the site into its own closed circuit.
This is impossible on a vertex tree, even for an interior row. -/
theorem preserves_at_tree {i j : D.Intervals}
    (link : (W).join (i,true) = (j,false))
    (tree : D.disk (D.hue i true)) (pair : D.paired i = j) :
    (W).flip i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact D.tree_open one_pos ((W).cut.cls (i,true)) tree ((W).paired_closed (d := (i,true)) (by
    change (W).join _ = (D.paired i,xor true ((W).flip i))
    rw [link,pair,h]; rfl))

include hs in
theorem paired_seam {s : R} (p : s ∈ splitSides D.s D.hs)
    (tree : D.disk (D.cluster (D.mid₂ s)))
    (pair : D.paired (.inr (J₀ s false)) = .inr (J₀ s true)) :
    ∀ b, D.cluster (D.end₂ s b) = D.cluster (D.mid₂ s) := by
  let i := J₀ s false
  have step := D.right.split_next _ _ hs p
  have no : ¬ Missing D.s D.hs i := by
    unfold Missing i
    rw [step]
    exact (J₀ s true).property.1
  have link : (W).join (.inr i,true) = (.inr (J₀ s true),false) := by
    rw [D.wire_track,Track.join,if_neg]
    · change (Sum.inr (roll D.s D.hs i),false) = (_,_)
      rw [show roll D.s D.hs i = J₀ s true from Subtype.ext
        ((roll_join _ _ no).trans step)]
    exact mt (D.axes₂.gap_iff (k := true) one_pos _).mp no
  have f := D.preserves_at_tree link tree pair
  have e (b) : D.hue (.inr (J₀ s true)) b = D.hue (.inr (J₀ s false)) b := by
    have h := D.paired_hue (.inr (J₀ s false)) b
    rw [pair,f,Bool.xor_false] at h
    exact h
  intro b
  cases b
  · exact (e false).symm.trans (D.mid_hue₂ hs p true)
  exact e true

end
end PolygonDissection.Research.RowGraph.Diagram
