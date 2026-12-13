import PolygonDissection.ProblemNormalizationClosure
import PolygonDissection.TargetSimpleTriangle
import PolygonDissection.TargetSimpleSquare
import PolygonDissection.SimplePolygonLocal

/-! Scope lemmas for the unchanged dissection predicates. -/
namespace PolygonDissection.InteriorScope
open Set ProblemStatement ProblemNormalization TargetCornerOwnership TargetSimpleTriangle
noncomputable section

def core (P : Set Plane) := closure (interior P)

lemma core_subset {P : Set Plane} (hc : IsClosed P) : core P ⊆ P :=
  closure_minimal interior_subset hc

lemma core_interior {P : Set Plane} (hc : IsClosed P) : interior (core P) = interior P :=
  (interior_mono (core_subset hc)).antisymm (interior_maximal subset_closure isOpen_interior)

lemma core_cover {ι : Type*} [Finite ι] (P : ι → Set Plane) (hc : ∀ i, IsClosed (P i))
    {T : Set Plane} (hT : core T = T) (cover : (⋃ i, P i) = T) :
    (⋃ i, core (P i)) = T := by
  have hd : Dense (⋂ i, (frontier (P i))ᶜ) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro i x
    rw [closure_compl, interior_frontier (hc i)]
    simp
  have hs : interior T ∩ (⋂ i, (frontier (P i))ᶜ) ⊆ ⋃ i, interior (P i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover ▸ interior_subset hx.1)
    exact mem_iUnion.mpr ⟨i, self_diff_frontier (P i) ▸ ⟨hi, mem_iInter.mp hx.2 i⟩⟩
  apply Subset.antisymm
  · rw [← cover]
    exact iUnion_mono fun i => core_subset (hc i)
  · rw [← hT]
    change closure (interior T) ⊆ ⋃ i, closure (interior (P i))
    rw [← closure_iUnion_of_finite]
    exact closure_minimal ((hd.open_subset_closure_inter isOpen_interior).trans
      (closure_mono hs)) isClosed_closure

def motionHomeo (f : RigidMotion) : Plane ≃ₜ Plane :=
  scaleHomeomorph f.toEquiv 1 one_ne_zero (fun x y => by simpa using f.preserves x y)

lemma image_core (f : RigidMotion) (P : Set Plane) :
    f.toEquiv '' core P = core (f.toEquiv '' P) := by
  let F := motionHomeo f
  change F '' closure (interior P) = closure (interior (F '' P))
  rw [F.image_closure, F.image_interior]

lemma regular_shared_iff {kind : Set Plane → Prop} (reg : ∀ P, kind P → core P = P)
    (T S : Set Plane) (n : ℕ) :
    SharedBoundaryDissection kind T S n ↔ CommonDissection kind T S n := by
  constructor
  · rintro ⟨P,f,h,ht,hs,dt,ds⟩
    exact ⟨P,f,h,ht,hs,fun i j hij => (dt hij).mono_left interior_subset,
      fun i j hij => (ds hij).mono_left interior_subset⟩
  · rintro ⟨P,f,h,ht,hs,dt,ds⟩
    refine ⟨P,f,h,ht,hs,?_,?_⟩
    · intro i j hij
      rw [← reg _ (h i)]
      exact (dt hij).closure_left isOpen_interior
    · intro i j hij
      have hr : core ((f i).toEquiv '' P i) = (f i).toEquiv '' P i := by
        rw [← image_core, reg _ (h i)]
      rw [← hr]
      exact (ds hij).closure_left isOpen_interior

/-- The open exterior of the triangle is the connected union of three
overlapping open barycentric half-planes. -/
theorem triangle_exterior (a : ℝ) (ha : 0 < a) : IsConnected (triangle a)ᶜ := by
  let U (i : Fin 3) := {p : Plane | coord a p i < 0}
  have eq : (triangle a)ᶜ = ⋃ i, U i := by
    ext p
    simp [mem_iff_coord a ha, U]
  have cv (i : Fin 3) : Convex ℝ (U i) := by
    intro p hp q hq s t hs ht hst
    change coord a (s • p + t • q) i < 0
    rw [show s = 1-t by linarith, coord_segment]
    change coord a p i < 0 at hp
    change coord a q i < 0 at hq
    by_cases hz : t = 0
    · simpa [hz] using hp
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hp.le)
        (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht (Ne.symm hz)) hq)
  have coords (s t : ℝ) :
      coord a (s*a+t*(a/2),t*TargetCornerGeometry.height a) = ![1-s-t,s,t] := by
    simp [coord, ha.ne', (TargetCornerGeometry.height_pos ha).ne']
  have meet (i j : Fin 3) : ((U i) ∩ (U j)).Nonempty := by
    have test (s t : ℝ) (hi : (![1-s-t,s,t] : Fin 3 → ℝ) i < 0)
        (hj : (![1-s-t,s,t] : Fin 3 → ℝ) j < 0) : ((U i) ∩ (U j)).Nonempty :=
      ⟨_, by change coord a _ i < 0; rwa [coords], by change coord a _ j < 0; rwa [coords]⟩
    fin_cases i <;> fin_cases j
    all_goals first
      | solve | apply test (-1) (-1) <;> norm_num
      | solve | apply test 3 (-1) <;> norm_num
      | solve | apply test (-1) 3 <;> norm_num
  rw [eq]
  exact ⟨(meet 0 0).imp (fun x hx => mem_iUnion.mpr ⟨0,hx.1⟩),
    IsPreconnected.iUnion_of_reflTransGen (fun i => (cv i).isPreconnected)
      (fun i j => .single (meet i j))⟩

/-- Each other connected interior reaches the exterior through its own
anchor. Taking the complement of the closed core keeps the passage open. -/
theorem anchored_complement {ι : Type*} {P : ι → Set Plane} {T : Set Plane}
    (reg : ∀ j, core (P j) = P j) (conn : ∀ j, IsPreconnected (interior (P j)))
    (cover : (⋃ j, P j) = T)
    (dis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (extc : IsConnected Tᶜ) (i : ι)
    (anchor : ∀ j, j ≠ i → ∃ x ∈ P j, x ∉ P i ∧ x ∉ interior T) :
    IsConnected (P i)ᶜ := by
  let E := (interior T)ᶜ ∩ (P i)ᶜ
  have subT : P i ⊆ T := cover ▸ subset_iUnion P i
  have sub : Tᶜ ⊆ E := fun x hx => ⟨fun h => hx (interior_subset h), fun h => hx (subT h)⟩
  have ec : IsConnected E := extc.subset_closure sub (by rw [closure_compl]; exact inter_subset_left)
  let part (j : ι) := E ∪ (P j \ P i)
  have pc (j : ι) : IsPreconnected (part j) := by
    by_cases h : j = i
    · simpa [part,h] using ec.isPreconnected
    have dj : Disjoint (interior (P j)) (P i) := by
      rw [← reg i]
      exact (dis h).closure_right isOpen_interior
    have jc := (conn j).subset_closure (t := P j \ P i)
      (fun x hx => ⟨interior_subset hx, dj.subset_compl_right hx⟩)
      (by change P j \ P i ⊆ core (P j); rw [reg]; exact diff_subset)
    obtain ⟨x,hx,hxi,hxt⟩ := anchor j h
    exact ec.isPreconnected.union x ⟨hxt,hxi⟩ ⟨hx,hxi⟩ jc
  have allparts : (⋃ j, part j) = (P i)ᶜ := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hj.elim (fun he => he.2) (fun he => he.2)
    · intro hx
      by_cases hT : x ∈ T
      · obtain ⟨j,hj⟩ := mem_iUnion.mp (cover ▸ hT)
        exact mem_iUnion.mpr ⟨j, Or.inr ⟨hj,hx⟩⟩
      · exact mem_iUnion.mpr ⟨i, Or.inl (sub hT)⟩
  obtain ⟨x,hx⟩ := ec.nonempty
  exact ⟨⟨x,hx.2⟩, allparts ▸ isPreconnected_iUnion
    ⟨x, mem_iInter.mpr (fun j => (show x ∈ part j from Or.inl hx))⟩ pc⟩

/-- A proper subset of a common boundary of two connected complementary
domains cannot separate them. No polygon or embedded graph is needed. -/
theorem minimal_separator {X : Type*} [TopologicalSpace X] {A C : Set X}
    (closed : IsClosed A) (regular : closure (interior A) = A)
    (inside : IsPreconnected (interior A)) (outside : IsPreconnected Aᶜ)
    (sub : C ⊆ frontier A) (separates : ¬ IsPreconnected Cᶜ) : C = frontier A := by
  apply sub.antisymm
  intro p hp
  by_contra miss
  have pin : p ∈ closure (interior A) := by rw [regular]; exact closed.closure_eq ▸ hp.1
  have pout : p ∈ closure Aᶜ := by rw [closure_compl]; exact hp.2
  have ins {U : Set X} (h : IsPreconnected U) (hx : p ∈ closure U) :
      IsPreconnected (insert p U) :=
    h.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  let W := insert p (interior A) ∪ insert p Aᶜ
  have wc : IsPreconnected W := (ins inside pin).union p (by simp) (by simp) (ins outside pout)
  apply separates
  apply wc.subset_closure
  · intro z hz hc
    rcases hz with (he | hi) | (he | ho)
    · exact miss (he ▸ hc)
    · exact (sub hc).2 hi
    · exact miss (he ▸ hc)
    · exact ho (closed.closure_eq ▸ (sub hc).1)
  · intro z _
    by_cases hz : z ∈ A
    · exact closure_mono (show interior A ⊆ W from
        (subset_insert _ _).trans subset_union_left) (by rwa [regular])
    · exact subset_closure (show z ∈ W from Or.inr (Or.inr hz))

/-- From the normalized original witness, preserving the indices and
motions, recover both exact covers and both connected sides of every core. -/
theorem normalized_cores {n : ℕ} (hn : n ≤ 3) {P : Fin n → Set Plane} {f : Fin n → RigidMotion}
    (hp : ∀ i, InteriorConnectedPolygon (P i))
    (ht : (⋃ i, P i) = triangle unitAreaSide) (hs : (⋃ i, (f i).toEquiv '' P i) = square 1)
    (dt : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (ds : Pairwise (fun i j => Disjoint (interior ((f i).toEquiv '' P i))
      (interior ((f j).toEquiv '' P j)))) :
    (⋃ i, core (P i)) = triangle unitAreaSide ∧
    (⋃ i, (f i).toEquiv '' core (P i)) = square 1 ∧
    Pairwise (fun i j => Disjoint (core (P i)) (interior (core (P j)))) ∧
    Pairwise (fun i j => Disjoint ((f i).toEquiv '' core (P i))
      (interior ((f j).toEquiv '' core (P j)))) ∧
    ∀ i, IsConnected (interior (core (P i))) ∧ IsConnected (core (P i))ᶜ ∧
      IsCompact (core (P i)) ∧ core (core (P i)) = core (P i) ∧
      frontier (core (P i)) ⊆ frontier (P i) := by
  have pos : 0 < unitAreaSide := by unfold unitAreaSide; positivity
  have cl (i) := (hp i).1.1.isClosed
  have imcl (i) : IsClosed ((f i).toEquiv '' P i) := (motionHomeo (f i)).isClosedMap _ (cl i)
  have rt := core_cover P cl (SimplePolygonLocal.simple_polygon_regular_closed _
    (simple_triangle _ pos)) ht
  have rs := core_cover _ imcl (SimplePolygonLocal.simple_polygon_regular_closed _
    TargetSimpleSquare.simple_unit_square) hs
  simp_rw [← image_core] at rs
  obtain ⟨_,e,he⟩ := corner_owners hn (fun i => core (P i)) f rt rs
  have reg (i) : core (core (P i)) = core (P i) :=
    congrArg closure (core_interior (cl i))
  refine ⟨rt,rs,?_,?_,?_⟩
  · intro i j hij
    rw [core_interior (cl j)]
    exact (dt hij).closure_left isOpen_interior
  · intro i j hij
    rw [image_core, image_core, core_interior (imcl j)]
    exact (ds hij).closure_left isOpen_interior
  · intro i
    have con (j) : IsConnected (interior (core (P j))) := core_interior (cl j) ▸ (hp j).2
    refine ⟨con i, anchored_complement reg (fun j => (con j).isPreconnected) rt ?_
      (triangle_exterior _ pos) i ?_, (hp i).1.1.of_isClosed_subset isClosed_closure
      (core_subset (cl i)), reg i, ?_⟩
    · simpa only [core_interior, cl] using dt
    · intro j hj
      let k := e.symm j
      have ej : e k = j := e.apply_symm_apply j
      exact ⟨_, (he k j).mpr ej, fun h => hj (ej.symm.trans ((he k i).mp h)),
        (TargetCornerGeometry.triangle_corner_frontier pos k).2⟩
    · intro x hx
      exact ⟨(closure_mono (core_subset (cl i))) hx.1, fun h =>
        hx.2 ((core_interior (cl i)).symm ▸ h)⟩

end
end PolygonDissection.InteriorScope

#print axioms PolygonDissection.InteriorScope.normalized_cores
#print axioms PolygonDissection.InteriorScope.minimal_separator
#print axioms PolygonDissection.InteriorScope.regular_shared_iff
