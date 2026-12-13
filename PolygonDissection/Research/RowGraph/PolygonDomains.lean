import Mathlib.GroupTheory.Perm.Fin
import PolygonDissection.Research.RowGraph.Banks
import PolygonDissection.Research.RowGraph.Incidence
import PolygonDissection.Research.RowGraph.AngularGerm

/-! # One side along the whole cycle and at most two complementary domains -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement CellOrientation GeometricSubdivision LocalPolygonGeometry Aligned
open Set Filter LeafStraightRuns SimplePolygonLocal
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {A F U V W : Set Plane} {a b : Plane}

theorem plane_rank : 1 < Module.rank ℝ Plane := by
  simp [Plane,one_add_one_eq_two]

/-- A proper open chamber with a nonempty open exterior has more
than countably many boundary points. -/
theorem frontier_escapes (o : IsOpen U) (u : U.Nonempty) (v : closure U ≠ univ)
    {S : Set Plane} (count : S.Countable) : ∃ x ∈ frontier U, x ∉ S := by
  by_contra! no
  have h := ((count.mono no).isConnected_compl_of_one_lt_rank plane_rank).2
  have eq := o.frontier_eq
  obtain ⟨x,m⟩ := u
  have e := h.subset_of_closure_inter_subset o
    ⟨x,by simp [eq,m],m⟩ (by rw [eq]; intro y; simp;tauto)
  obtain ⟨y,g⟩ := nonempty_compl.mpr v
  exact g (subset_closure (e (fun f => g f.1)))

theorem HalfGerm.either {p : Plane} (op : IsOpen U) (n : a ≠ b) (hp : p ∈ closure U)
    (h : ∀ k, HalfGerm U a b k p ∨ HalfGerm Uᶜ a b k p) : ∃ k, HalfGerm U a b k p := by
  by_contra! no
  have m := (h _).resolve_left (no true)
  have t := (h _).resolve_left (no false)
  let W := {x | x ∈ flank a b true → x ∈ Uᶜ} ∩ {x | x ∈ flank a b false → x ∈ Uᶜ}
  have e : W ∈ nhds p := inter_mem m t
  obtain ⟨A,sub,o,w⟩ := mem_nhds_iff.mp e
  have zero (x) (h : x ∈ A ∩ U) : signedLine a b x = 0 := by
    rcases lt_trichotomy (signedLine a b x) 0 with s|s|s
    · exact ((sub h.1).2 s h.2).elim
    · exact s
    exact ((sub h.1).1 s h.2).elim
  obtain ⟨x,hx⟩ := mem_closure_iff.mp hp _ o w
  obtain ⟨z,d⟩ := normal n
  obtain ⟨r,g,(rpos : 0 < r)⟩ := ((shift_near z (o.inter op) hx).and
    (self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), t ∈ Ioi 0)).exists
  have k := zero _ g
  rw [offset,zero _ hx,zero_add] at k
  exact (mul_pos rpos d).ne' k

variable {n : ℕ} {v : Fin n → Plane}

local notation "N" => ProblemStatement.next
local notation "E" => ProblemStatement.edge

/-- Every bounded open region whose frontier lies in this simple
polygon occupies the same side along every edge. It suffices that
the region miss a nonempty open set. -/
theorem bank_trace (op : IsOpen U) (u : U.Nonempty) (out : closure U ≠ univ)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier U ⊆ ⋃ k, E v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ E v k ∩ E v l,
      (x = v k ∨ x = v (N k)) ∧ (x = v l ∨ x = v (N l))) :
    ∃ l : Bool, ∀ k, Bank U (v k) (v (N k)) l := by
  have ne (k) : v k ≠ v (N k) := hv.ne (next_ne_self hn k).symm
  have at_edge (k) (x) (m : x ∈ openSegment ℝ (v k) (v (N k))) :
      ∃ r > 0, Metric.ball x r ∩ frontier U ⊆ edgeSet (v k) (v (N k)) := by
    have g := Incidence.near (locallyFinite_of_finite (E v)) (fun i => by
      rw [ProblemStatement.edge,← edgeSet_eq_segment];exact edgeSet_isClosed ..) x
    obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp g
    refine ⟨r,p,fun y z => ?_⟩
    obtain ⟨i,t⟩ := mem_iUnion.mp (hb z.2)
    have e : k = i := by
      by_contra f
      rcases (hs k i f x ⟨openSegment_subset_segment ℝ _ _ m,h z.1 i t⟩).1 with rfl|rfl
      · exact ne _ (left_mem_openSegment_iff.mp m)
      exact ne _ (right_mem_openSegment_iff.mp m)
    rwa [← e,ProblemStatement.edge,← edgeSet_eq_segment] at t
  have decide (k) := uniform op (ne k) (at_edge k)
  obtain ⟨p,t,z⟩ := frontier_escapes op u out (countable_range v)
  obtain ⟨i,h⟩ := mem_iUnion.mp (hb t)
  have m : p ∈ openSegment ℝ (v i) (v (N i)) := by
    exact mem_openSegment_of_ne_left_right (fun e => z ⟨i,e⟩) (fun e => z ⟨_,e⟩) h
  obtain ⟨l,a⟩ := HalfGerm.either op (ne i) t.1 (fun l =>
    (decide i l).imp (fun h => h p m) (fun h => h p m))
  have seed := (decide i l).resolve_right (fun k => HalfGerm.disjoint a (k p m) (ne i)
    (by rwa [edgeSet_eq_segment]) disjoint_compl_right)
  let σ := finRotate n
  have e (k) : σ k = ProblemStatement.next k := rotate_eq_next k
  have simple (i j) (ij : i ≠ j) :
      edgeSet (v i) (v (σ i)) ∩ edgeSet (v j) (v (σ j)) ⊆
        ({v i,v (σ i)} : Set Plane) ∩ {v j,v (σ j)} := by
    simp only [e,edgeSet_eq_segment]
    intro x hx
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff] using hs i j ij x hx
  have ne' (k) : σ k ≠ k := by rw [e];exact next_ne_self hn k
  refine ⟨l,fun j => along_cycle ((isCycle_finRotate_of_le (show 2 ≤ n by omega)).sameCycle
    (ne' i) (ne' j)) (P := fun k => Bank U (v k) (v (N k)) l) seed ?_⟩
  intro k _ first
  rw [show finRotate n k = N k from e k]
  apply (decide _ _).resolve_right
  intro second
  obtain ⟨r,rp,h⟩ := local_boundary_at_vertex v hv σ simple (σ k)
  rw [σ.symm_apply_apply] at h
  have n := ne' k
  have d : σ (σ k) ≠ k := by rw [e,e];exact next_next_ne_self hn k
  apply Bank.pass (ne k) (ne _).symm _ rp _ first second
  · simp only [← e]
    intro x hx hy
    obtain ⟨a,b⟩ := simple k (σ k) n.symm ⟨hx,hy⟩
    exact (mem_insert_iff.mp a).resolve_left fun e => hv.ne n.symm
      (e.symm.trans ((mem_insert_iff.mp b).resolve_right fun f => hv.ne d (f.symm.trans e)))
  · simp only [← e]
    intro x hx
    have m := hb hx.2
    simp only [ProblemStatement.edge,← e,← edgeSet_eq_segment] at m
    exact ((h x hx.1).mp m).symm

theorem edge_trace (b : SimpleBoundary A) (o : IsOpen U) (u : U.Nonempty)
    (proper : closure U ≠ univ) (f : frontier U ⊆ frontier A) : frontier A ⊆ closure U := by
  obtain ⟨n,h,v,i,e,s⟩ := b
  rw [e] at f ⊢
  obtain ⟨l,k⟩ := bank_trace o u proper h i f s
  exact iUnion_subset fun j => (k j).limit (i.ne (next_ne_self h j).symm)

/-- Regularity is a conclusion, even in the absence of a convexity
or connectedness assumption on the region. -/
theorem regular_closed (cl : IsClosed A) (b : SimpleBoundary A) (u : (interior A).Nonempty)
    (out : A ≠ univ) : closure (interior A) = A := by
  have le : closure (interior A) ⊆ A := closure_minimal interior_subset cl
  have h := edge_trace b isOpen_interior u
    (fun e => out (univ_subset_iff.mp (e ▸ le))) (frontier_interior_subset)
  refine le.antisymm fun x hx => ?_
  by_cases i : x ∈ interior A
  · exact subset_closure i
  exact h ⟨subset_closure hx,i⟩

theorem simple_regular (A : Set Plane) (s : SimplePolygon A) : closure (interior A) = A :=
  regular_closed s.1.isClosed s.2.2 s.2.1 s.1.ne_univ

private theorem proper (v : V.Nonempty) (op : IsOpen V) (d : Disjoint U V) :
    closure U ≠ univ := by
  obtain ⟨x,hx⟩ := v
  intro e
  obtain ⟨y,i,j⟩ := mem_closure_iff.mp (show x ∈ closure U by rw [e]; trivial) V op hx
  exact disjoint_left.mp d j i

/-- Complementary chambers of an embedded polygon: at most two.
Only containment of all three frontiers in the same cycle is needed. -/
theorem two_banks (s : SimpleBoundary A)
    (u : IsOpen U) (v : IsOpen V) (w : IsOpen W)
    (fu : frontier U ⊆ frontier A) (fv : frontier V ⊆ frontier A) (fw : frontier W ⊆ frontier A)
    (p : U.Nonempty) (q : V.Nonempty) (r : W.Nonempty)
    (d : Disjoint U W) (e : Disjoint V W) : (U ∩ V).Nonempty := by
  obtain ⟨n,h,f,i,g,s⟩ := s
  rw [g] at fu fv fw
  obtain ⟨a,x⟩ := bank_trace u p (proper r w d) h i fu s
  obtain ⟨b,y⟩ := bank_trace v q (proper r w e) h i fv s
  obtain ⟨c,z⟩ := bank_trace w r (proper p u d.symm) h i fw s
  let k : Fin n := ⟨0,by omega⟩
  have ne := i.ne (next_ne_self h k).symm
  have ac : a = !c := Bool.eq_not_of_ne (by rintro rfl;exact (x k).conflict (z k) ne d)
  have bc : b = !c := Bool.eq_not_of_ne (by rintro rfl;exact (y k).conflict (z k) ne e)
  rw [ac] at x
  rw [bc] at y
  exact not_disjoint_iff_nonempty_inter.mp ((x k).conflict (y k) ne)

theorem boundary_component (o : IsOpen U) (x : Plane) :
    frontier (connectedComponentIn U x) ⊆ frontier U := by
  rw [o.connectedComponentIn.frontier_eq,o.frontier_eq]
  rintro z ⟨a,b⟩
  refine ⟨closure_mono (connectedComponentIn_subset U x) a,fun zU => b ?_⟩
  obtain ⟨w,left,right⟩ := mem_closure_iff.mp a _ o.connectedComponentIn
    (mem_connectedComponentIn zU)
  rw [connectedComponentIn_eq right,← connectedComponentIn_eq left]
  exact mem_connectedComponentIn zU

/-- There is one interior domain. Applying this to the closed
exterior gives the other. -/
theorem domain (cl : IsClosed A) (s : SimpleBoundary A)
    (inside : (interior A).Nonempty) (out : A ≠ univ) : IsConnected (interior A) := by
  obtain ⟨x,hx⟩ := inside
  suffices connectedComponentIn (interior A) x = interior A by
    exact this ▸ (isConnected_connectedComponentIn_iff.mpr hx)
  refine Subset.antisymm (connectedComponentIn_subset _ _) fun y hy => ?_
  have e (z) : frontier (connectedComponentIn (interior A) z) ⊆ frontier A :=
    (boundary_component isOpen_interior z).trans frontier_interior_subset
  have d (z) : Disjoint (connectedComponentIn (interior A) z) Aᶜ :=
    disjoint_compl_right.mono_left ((connectedComponentIn_subset _ _).trans interior_subset)
  obtain ⟨a,u,v⟩ := two_banks s isOpen_interior.connectedComponentIn isOpen_interior.connectedComponentIn
    cl.isOpen_compl (e x) (e y) (frontier_compl A).subset
    ⟨x,mem_connectedComponentIn hx⟩ ⟨y,mem_connectedComponentIn hy⟩ (nonempty_compl.mpr out)
    (d x) (d y)
  rw [connectedComponentIn_eq u,← connectedComponentIn_eq v]
  exact mem_connectedComponentIn hy

/-- A constant inside bit on an embedded polygon. The closed set may
be unbounded. Consistency at flat vertices uses the same trace. -/
theorem orientation (P : Set Plane) {n : ℕ} (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (hc : IsClosed P) (hr : closure (interior P) = P) :
    ∃ l : Bool, ∀ k t, 0 < t → t < 1 →
      SideAt P (v k) (v (ProblemStatement.next k))
        (edgePoint (v k) (v (ProblemStatement.next k)) t) l := by
  have f : (frontier P).Nonempty := by
    let k : Fin n := ⟨0,by omega⟩
    rw [hb]
    exact ⟨_,mem_iUnion.mpr ⟨k,left_mem_segment ℝ (v k) (v (ProblemStatement.next k))⟩⟩
  obtain ⟨p,q⟩ := nonempty_frontier_iff.mp f
  have u : (interior P).Nonempty := by rwa [← closure_nonempty_iff,hr]
  have sub : frontier (interior P) ⊆ ⋃ k, ProblemStatement.edge v k := hb ▸ frontier_interior_subset
  obtain ⟨l,z⟩ := bank_trace isOpen_interior u (by rwa [hr]) hn hv sub hs
  have dual : frontier Pᶜ ⊆ ⋃ k, ProblemStatement.edge v k := by rw [frontier_compl,hb]
  have miss : closure Pᶜ ≠ univ := by
    rw [closure_compl]
    exact compl_ne_univ.mpr u
  obtain ⟨r,y⟩ := bank_trace hc.isOpen_compl (nonempty_compl.mpr q) miss hn hv dual hs
  have diff : r = (!l) := by
    by_contra not
    have e : r = l := by cases r <;> cases l <;> simp_all
    subst r
    let i : Fin n := ⟨0,by omega⟩
    exact (z i).conflict (y i) (hv.ne (next_ne_self hn i).symm)
      (disjoint_compl_right.mono_left interior_subset)
  subst r
  refine ⟨l,fun i t h k => ?_⟩
  have a := inside_point (a := v i) (b := v (N i)) t h k
  exact (z i _ a).sideAt (Eventually.mono (y i _ a) fun _ w x g => w x (interior_subset g))
    (hv.ne (next_ne_self hn i).symm)

end
end PolygonDissection.Research.RowGraph.Secant
