import PolygonDissection.Research.Filling.Layer

/-! # Coarsening at most three pieces with connected interiors -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

variable {n : ℕ} {P : Fin n → Set Plane} {i j k : Fin n}

/-- Cancel a common image, allowing unrelated orientations. -/
theorem exchanged (f g h : RigidMotion) (eq : f.toEquiv '' U = g.toEquiv '' V) :
    RigidImage V (h.toEquiv '' U) := by
  refine ⟨⟨(g.toEquiv.trans f.toEquiv.symm).trans h.toEquiv,?_⟩,?_⟩
  · intro x y
    simp only [Equiv.trans_apply,h.preserves]
    rw [← f.preserves (f.toEquiv.symm _) (f.toEquiv.symm _),Equiv.apply_symm_apply,Equiv.apply_symm_apply,g.preserves]
  change (h.toEquiv ∘ f.toEquiv.symm ∘ g.toEquiv) '' V = _
  rw [image_comp,image_comp,← eq,Equiv.symm_image_image]

variable {f : Fin n → RigidMotion}

/-- The label of the inner piece may change. Its shape cannot.
Cancellation then identifies the shape of the other piece. -/
theorem Layer.match_outer {u v : Fin n} (a : Layer H P F i j k)
    (b : Layer G (fun l => (f l).toEquiv '' P l) ((f i).toEquiv '' F) i u v) :
    RigidImage (P k) ((f v).toEquiv '' P v) := by
  have t : (f i).toEquiv '' P j = (f u).toEquiv '' P u := by
    rw [a.inner,b.inner]
    rw [← image_diff (f i).toEquiv.injective]
    exact (motionHomeo (f i)).image_closure _
  rcases (a.all v).resolve_left b.distinct.2.1 with rfl|rfl
  · have uk : u = k := ((a.all u).resolve_left b.distinct.1).resolve_left b.distinct.2.2
    subst u
    exact exchanged _ _ _ t
  exact ⟨_,rfl⟩

theorem one_piece (s : SimplePolygon H) (h : RigidImage H G) :
    CommonDissection SimplePolygon H G 1 := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨fun _ => H,fun _ => f,fun _ => s,iUnion_const _,iUnion_const _,
    fun _ _ n => (n (Subsingleton.elim ..)).elim,fun _ _ n => (n (Subsingleton.elim ..)).elim⟩

theorem two_pieces (s : SimplePolygon A) (t : SimplePolygon F)
    (r : RigidImage A U) (w : RigidImage F V)
    (left : Disjoint (interior A) (interior F))
    (right : Disjoint (interior U) (interior V)) :
    CommonDissection SimplePolygon (A ∪ F) (U ∪ V) 2 := by
  obtain ⟨f,rfl⟩ := r
  obtain ⟨g,rfl⟩ := w
  have cover (X : Fin 2 → Set Plane) : (⋃ i, X i) = X 0 ∪ X 1 := by
    ext
    simp [Fin.exists_fin_two]
  have dis (X : Fin 2 → Set Plane) (h : Disjoint (interior (X 0)) (interior (X 1))) :
      Pairwise (fun i j => Disjoint (interior (X i)) (interior (X j))) := by
    intro i j n
    fin_cases i <;> fin_cases j
    · exact (n rfl).elim
    · exact h
    · exact h.symm
    exact (n rfl).elim
  refine ⟨![A,F],![f,g],Fin.forall_fin_two.mpr ⟨s,t⟩,cover _,cover _,dis _ left,dis _ right⟩

/-- A family with at most three interior-connected pieces can be
replaced by simple polygons without increasing the number of pieces.

If a hole remains after regularization, either the hosts are
congruent or a two-piece witness suffices. No identification of
the indices occupying the same hole in both placements is assumed. -/
theorem coarsen (s : SimplePolygon H) (t : SimplePolygon G) (h : n ≤ 3)
    (m : CommonDissection InteriorConnectedPolygon H G n) :
    ∃ k ≤ n, CommonDissection SimplePolygon H G k := by
  obtain ⟨P,f,d,b⟩ := both_partitions s t m
  have full {i : Fin n} {F} (e : Envelope (P i) F) :
      F = H ↔ (f i).toEquiv '' F = G := by
    have r : Envelope ((f i).toEquiv '' P i) ((f i).toEquiv '' F) :=
      e.transport (motionHomeo (f i))
    rw [d.full_iff e,b.full_iff r,
      ProblemArea.area_rigid_image,d.equal_area b]
  by_cases complete : ∃ i F, Envelope (P i) F ∧ F = H
  · obtain ⟨i,F,e,eq⟩ := complete
    subst F
    exact ⟨1,Nat.zero_lt_of_lt i.isLt,one_piece s ⟨f i,(full e).mp rfl⟩⟩
  push_neg at complete
  by_cases holes : ∃ i F, Envelope (P i) F ∧ F ≠ P i
  · obtain ⟨i,F,e,hole⟩ := holes
    have prop := complete i F e
    obtain ⟨j,k,a⟩ := d.layer h e hole prop
    obtain ⟨u,l,c⟩ := b.layer h (e.transport (motionHomeo (f i)))
      (fun eq => hole ((f i).toEquiv.injective.image_injective eq)) ((full e).not.mp prop)
    have size : 2 ≤ n := by have := a.distinct.1; omega
    refine ⟨2,size,?_⟩
    rw [← a.cover,← c.cover]
    exact two_pieces (d.simple e) (d.simple_outer e a (complete k))
      ⟨f i,rfl⟩ (a.match_outer c) (a.outer.mono_right interior_subset)
      (c.outer.mono_right interior_subset)
  push_neg at holes
  refine ⟨n,le_rfl,P,f,?_,d.cover,b.cover,
    fun _ _ m => (d.dis m).mono_right interior_subset,
    fun _ _ m => (b.dis m).mono_right interior_subset⟩
  intro i
  obtain ⟨F,e⟩ := d.fills i
  exact holes i F e ▸ d.simple e

/-- For any two simple polygon hosts, minimum piece counts agree
through three for these two conventions, even for nonconvex hosts. -/
theorem at_most_iff (s : SimplePolygon H) (t : SimplePolygon G) (h : n ≤ 3) :
    (∃ k ≤ n, CommonDissection InteriorConnectedPolygon H G k) ↔
    (∃ k ≤ n, CommonDissection SimplePolygon H G k) := by
  constructor
  · rintro ⟨k,m,d⟩
    obtain ⟨l,e,c⟩ := coarsen s t (m.trans h) d
    exact ⟨l,e.trans m,c⟩
  rintro ⟨k,m,P,f,p,c⟩
  exact ⟨k,m,P,f,fun i => interior_piece (p i),c⟩

theorem reduce (s : SimplePolygon H) (t : SimplePolygon G) :
    AtMostThree InteriorConnectedPolygon H G → AtMostThree SimplePolygon H G :=
  (at_most_iff s t le_rfl).mp

end
end PolygonDissection.Research.Filling
