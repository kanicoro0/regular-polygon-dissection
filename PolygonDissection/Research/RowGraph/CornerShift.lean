import PolygonDissection.Research.RowGraph.CommonNormal

/-! # One-sided germs, their transport and the two banks of an edge -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement CellOrientation GeometricSubdivision LocalPolygonGeometry Aligned
open Set Filter
open scoped Classical Topology ComplexConjugate
noncomputable section

open CellFaceOrder LeafStraightRuns SimplePolygonLocal
variable {z : ℂ} {a b c x y p : Plane} {U : Set Plane} {l : Bool}

theorem pullback {a b : Plane} {z : ℂ} (h : z ∈ segment ℝ (coord a) (coord b)) :
    (z.re,z.im) ∈ segment ℝ a b := by
  obtain ⟨x,y,hx,hy,add,rfl⟩ := h
  exact ⟨x,y,hx,hy,add,by ext <;> simp [coord]⟩

def horizontal (z : ℂ) (x : Plane) := (z * coord x).re

theorem rising (h : 0 < (z * (coord b - coord a)).re) :
    InjOn (horizontal z) (edgeSet a b) ∧
    ∀ x ∈ edgeSet a b, horizontal z x ∈ Icc (horizontal z a) (horizontal z b) := by
  have e (t) : horizontal z (edgePoint a b t) =
      horizontal z a + t * (z * (coord b - coord a)).re := by
    simp [horizontal,coord,edgePoint]
    ring
  constructor
  · rintro _ ⟨t,_,rfl⟩ _ ⟨s,_,rfl⟩ eq
    rw [e,e,add_right_inj] at eq
    rw [mul_right_cancel₀ h.ne' eq]
  rintro _ ⟨t,⟨p,q⟩,rfl⟩
  have g := mul_le_of_le_one_left h.le q
  rw [e]
  refine ⟨le_add_of_nonneg_right (mul_nonneg p h.le),?_⟩
  rw [mul_sub,Complex.sub_re] at g ⊢
  unfold horizontal
  linarith only [g]

/-- The two consecutive sides form a graph over a single axis. -/
theorem graph (h : 0 < (z * (coord b - coord a)).re)
    (k : 0 < (z * (coord c - coord b)).re) :
    InjOn (horizontal z) (edgeSet a b ∪ edgeSet b c) := by
  obtain ⟨p,u⟩ := rising h
  obtain ⟨q,v⟩ := rising k
  have cross {x y} (hx : x ∈ edgeSet a b) (hy : y ∈ edgeSet b c)
      (e : horizontal z x = horizontal z y) : x = y := by
    have m := (u _ hx).2
    have n := (v _ hy).1
    exact (p hx (by rw [edgeSet_eq_segment]; exact right_mem_segment ..)
      (le_antisymm m (n.trans_eq e.symm))).trans
      (q (by rw [edgeSet_eq_segment]; exact left_mem_segment ..) hy (le_antisymm n (e.symm.trans_le m)))
  rintro x (hx|hx) y (hy|hy) e
  · exact p hx hy e
  · exact cross hx hy e
  · exact (cross hy hx e.symm).symm
  exact q hx hy e

/-- A small upward translation of a connected part of a graph
misses the graph. In particular both ends stay on the same side. -/
theorem slide {P S U : Set Plane} (c : IsClosed P)
    (o : IsOpen U) (conv : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U)
    (sub : U ∩ frontier P ⊆ S) (inj : InjOn (horizontal z) S)
    (path : segment ℝ x y ⊆ S) (ne : z ≠ 0) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift z t x ∈ interior P ↔ shift z t y ∈ interior P := by
  filter_upwards [shift_near z o hx,shift_near z o hy,self_mem_nhdsWithin] with t h k (p : 0 < t)
  let C := segment ℝ (shift z t x) (shift z t y)
  have d : Disjoint C (frontier P) := by
    apply disjoint_left.mpr
    intro w hw m
    have e : C = (shift z t) '' segment ℝ x y := by
      simp only [C,shift,add_comm _ (t • _),segment_translate_image]
    have a := sub ⟨conv.segment_subset h k hw,m⟩
    rw [e] at hw
    obtain ⟨u,r,rfl⟩ := hw
    have f : shift z t u = u := inj a (path r) (by
      simp [horizontal,coord,shift]; ring)
    have g : t • (z.im,z.re) = (0 : Plane) := add_left_cancel (f.trans (add_zero u).symm)
    have b := (smul_eq_zero.mp g).resolve_left p.ne'
    exact ne (Complex.ext (congrArg Prod.snd b) (congrArg Prod.fst b))
  rcases RegularClosedFromSectors.side_dichotomy P C c (convex_segment ..).isPreconnected d with g|g
  · exact iff_of_true (g (left_mem_segment ..)) (g (right_mem_segment ..))
  exact iff_of_false (fun u => g (left_mem_segment ..) (interior_subset u))
    (fun u => g (right_mem_segment ..) (interior_subset u))

def flank (a b : Plane) (l : Bool) : Set Plane :=
  {x | if l then 0 < signedLine a b x else signedLine a b x < 0}

/-- The region contains a germ on one prescribed side of the line. -/
def HalfGerm (U : Set Plane) (a b : Plane) (l : Bool) (p : Plane) : Prop :=
  ∀ᶠ x in nhds p, x ∈ flank a b l → x ∈ U

theorem flank_convex (a b : Plane) (l : Bool) : Convex ℝ (flank a b l) := by
  intro x i y j s t hs ht e
  have d : signedLine a b (s • x + t • y) = s * signedLine a b x + t * signedLine a b y := by
    rw [show s = 1-t by linarith]
    simp [signedLine,AffineSectorTransport.det]; ring
  simp only [flank,mem_setOf,d] at i j ⊢
  by_cases h : 0 < s
  · cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at i j ⊢ <;> nlinarith
  have u : s = 0 := by linarith
  simpa [u,show t = 1 by linarith] using j

theorem moving_off_line {z : ℂ} (l : Bool) (h : 0 < (z * (coord b - coord a)).re)
    (m : signedLine a b p = 0) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift (if l then z else -z) t p ∈ flank a b l := by
  filter_upwards [self_mem_nhdsWithin] with t (e : 0 < t)
  cases l <;> simp only [flank,mem_setOf,Bool.false_eq_true,if_false,if_true,offset,
    m,zero_add,neg_mul,Complex.neg_re,mul_neg,neg_lt_zero]
  all_goals exact mul_pos e h

theorem moving {z : ℂ} (l : Bool) (h : 0 < (z * (coord b - coord a)).re)
    (m : p ∈ edgeSet a b) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift (if l then z else -z) t p ∈ flank a b l :=
  moving_off_line l h (on_line m)

theorem normal (ne : a ≠ b) : ∃ z : ℂ, 0 < (z * (coord b - coord a)).re := by
  refine ⟨conj (coord b - coord a),?_⟩
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_pos.mpr (sub_ne_zero.mpr (coord_injective.ne ne.symm))

theorem HalfGerm.dense_on_line (h : HalfGerm U a b l p) (ne : a ≠ b) (m : signedLine a b p = 0) :
    p ∈ closure (U ∩ flank a b l) := by
  obtain ⟨z,k⟩ := normal ne
  apply mem_closure_iff.mpr
  intro N o hp
  obtain ⟨W,f,g,x⟩ := mem_nhds_iff.mp (show {x | x ∈ flank a b l → x ∈ U} ∈ nhds p from h)
  obtain ⟨t,w,n,q⟩ := ((shift_near _ g x).and
    ((shift_near _ o hp).and (moving_off_line l k m))).exists
  exact ⟨_,n,f w q,q⟩

theorem HalfGerm.dense (h : HalfGerm U a b l p) (ne : a ≠ b) (m : p ∈ edgeSet a b) :
    p ∈ closure (U ∩ flank a b l) :=
  h.dense_on_line ne (on_line m)

/-- The trace of a half-plane germ contains a neighbourhood
on the whole line, in both directions from the base point. -/
theorem HalfGerm.both_ways (h : HalfGerm U a b l p) (ne : a ≠ b) :
    ∀ᶠ x in nhds p, signedLine a b x = 0 → x ∈ closure U :=
  Eventually.mono (Eventually.eventually_nhds h) fun _ hx m =>
    closure_mono inter_subset_left (HalfGerm.dense_on_line hx ne m)

theorem HalfGerm.disjoint (h : HalfGerm U a b l p) {V : Set Plane} (k : HalfGerm V a b l p)
    (ne : a ≠ b) (m : p ∈ edgeSet a b) (d : Disjoint U V) : False :=
  (show p ∉ closure ((U ∩ V) ∩ flank a b l) by simp [disjoint_iff_inter_eq_empty.mp d])
    (HalfGerm.dense (U := U ∩ V) (l := l) ((Eventually.and h k).mono
      (fun _ t y => ⟨t.1 y,t.2 y⟩)) ne m)

theorem local_flank_line (op : IsOpen U) {r : ℝ} (pos : 0 < r)
    (line : ∀ y ∈ Metric.ball p r ∩ frontier U, signedLine a b y = 0) (l : Bool) :
    HalfGerm U a b l p ∨ HalfGerm Uᶜ a b l p := by
  let S := Metric.ball p r ∩ flank a b l
  have d : closure U ∩ S ⊆ U := by
    rintro x ⟨near,m,hx⟩
    by_contra h
    have e := line _ ⟨m,near,fun z => h (interior_subset z)⟩
    cases l <;> simp [flank,e] at hx
  by_cases g : (S ∩ U).Nonempty
  · have z := ((convex_ball p r).inter (flank_convex a b l)).isPreconnected.subset_of_closure_inter_subset op g d
    exact .inl (Eventually.mono (Metric.ball_mem_nhds p pos) (fun _ h hx => z ⟨h,hx⟩))
  exact .inr (Eventually.mono (Metric.ball_mem_nhds p pos) (fun x h hx v => g ⟨x,⟨h,hx⟩,v⟩))

theorem local_flank (op : IsOpen U) {r : ℝ} (pos : 0 < r)
    (line : Metric.ball p r ∩ frontier U ⊆ edgeSet a b) (l : Bool) :
    HalfGerm U a b l p ∨ HalfGerm Uᶜ a b l p :=
  local_flank_line op pos (fun _ h => on_line (line h)) l

/-- The colour on one side cannot change along an open edge. -/
def Bank (U : Set Plane) (a b : Plane) (l : Bool) : Prop :=
  ∀ p ∈ openSegment ℝ a b, HalfGerm U a b l p

theorem uniform_line (op : IsOpen U) (ne : a ≠ b)
    (star : ∀ p ∈ openSegment ℝ a b,
      ∃ r > 0, ∀ y ∈ Metric.ball p r ∩ frontier U, signedLine a b y = 0)
    (l : Bool) : Bank U a b l ∨ Bank Uᶜ a b l := by
  let A := {p | HalfGerm U a b l p}
  let B := {p | HalfGerm Uᶜ a b l p}
  have cover : openSegment ℝ a b ⊆ A ∪ B := by
    intro p m
    obtain ⟨r,h,g⟩ := star p m
    exact local_flank_line op h g l
  by_cases first : (openSegment ℝ a b ∩ A).Nonempty
  · left
    intro p hp
    refine (cover hp).resolve_right fun k => ?_
    obtain ⟨x,hx,i,j⟩ := (convex_openSegment a b : Convex ℝ _).isPreconnected A B
      isOpen_setOf_eventually_nhds isOpen_setOf_eventually_nhds cover first ⟨p,hp,k⟩
    exact HalfGerm.disjoint i j ne (edgeSet_eq_segment .. ▸ openSegment_subset_segment ℝ a b hx)
      disjoint_compl_right
  exact .inr fun p m => (cover m).resolve_left fun k => first ⟨p,m,k⟩

theorem uniform (op : IsOpen U) (ne : a ≠ b)
    (star : ∀ p ∈ openSegment ℝ a b, ∃ r > 0, Metric.ball p r ∩ frontier U ⊆ edgeSet a b)
    (l : Bool) : Bank U a b l ∨ Bank Uᶜ a b l := by
  apply uniform_line op ne _ l
  intro p m
  obtain ⟨r,pos,h⟩ := star p m
  exact ⟨r,pos,fun _ y => on_line (h y)⟩

/-- The two one-sided traces also decide membership on the line. -/
theorem HalfGerm.sideAt {P : Set Plane} (u : HalfGerm (interior P) a b l p)
    (v : HalfGerm (interior P)ᶜ a b (!l) p) (ne : a ≠ b) : SideAt P a b p l := by
  obtain ⟨S,t,o,m⟩ := mem_nhds_iff.mp (Eventually.and u (Eventually.and v (v.both_ways ne)))
  refine ⟨S,o,m,fun y h => ⟨fun i => ?_,(t h).1⟩⟩
  have d := (t h).2
  have nz : signedLine a b y ≠ 0 := fun eq =>
    (closure_minimal (Subset.refl _) isOpen_interior.isClosed_compl (d.2 eq)) i
  have z : y ∉ flank a b (!l) := fun e => d.1 e i
  cases l <;> simp [flank] at z ⊢ <;> exact z.lt_of_ne (by first | exact nz | exact nz.symm)

theorem inside_point (t : ℝ) (h : 0 < t) (k : t < 1) :
    edgePoint a b t ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image]
  exact ⟨t,⟨h,k⟩,by ext <;> simp [edgePoint] <;> ring⟩

theorem Bank.limit (h : Bank U a b l) (ne : a ≠ b) :
    segment ℝ a b ⊆ closure U := by
  rw [← closure_openSegment]
  exact closure_minimal (fun p m => closure_mono inter_subset_left
    ((h p m).dense ne (edgeSet_eq_segment .. ▸ openSegment_subset_segment ℝ a b m)))
    isClosed_closure

theorem Bank.conflict {V} (u : Bank U a b l) (v : Bank V a b l)
    (ne : a ≠ b) (d : Disjoint U V) : False := by
  obtain ⟨p,m⟩ := (show (openSegment ℝ a b).Nonempty from
    ⟨_,⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩⟩)
  exact (u p m).disjoint (v p m) ne (edgeSet_eq_segment .. ▸ openSegment_subset_segment ℝ a b m) d

theorem HalfGerm.approach {z : ℂ} {x : Plane} (h : HalfGerm U a b l x)
    (d : 0 < (z * (coord b - coord a)).re) (m : x ∈ segment ℝ a b) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift (if l then z else -z) t x ∈ interior U := by
  have o : IsOpen (flank a b l) := by
    have t : Continuous (signedLine a b) := by unfold signedLine AffineSectorTransport.det; fun_prop
    cases l
    · exact isOpen_lt t continuous_const
    exact isOpen_lt continuous_const t
  let W := {y | HalfGerm U a b l y}
  have k : IsOpen W := isOpen_setOf_eventually_nhds
  filter_upwards [shift_near _ k (show x ∈ W from h), moving l d
    (show x ∈ edgeSet a b by rwa [edgeSet_eq_segment])] with t a b
  exact mem_interior_iff_mem_nhds.mpr (Eventually.mp (o.mem_nhds b) a)

/-- Rephrase the neighbourhood predicate on each side of the edge. -/
theorem side_bank (l : Bool) {P : Set Plane} {s : Bool}
    (side : ∀ t, 0 < t → t < 1 → SideAt P a b (edgePoint a b t) s) :
    Bank (if s = l then interior P else (interior P)ᶜ) a b l := by
  intro p m
  rw [openSegment_eq_image] at m
  obtain ⟨t,⟨h,g⟩,rfl⟩ := m
  dsimp only
  rw [show (1-t) • a + t • b = edgePoint a b t by ext <;> simp [edgePoint] <;> ring]
  obtain ⟨V,o,x,k⟩ := side _ h g
  filter_upwards [o.mem_nhds x] with y hy
  have i := k y hy
  intro m
  cases l <;> cases s <;> simp [flank,i] at m ⊢ <;> first | exact m | exact m.le

theorem Bank.mono {V : Set Plane} (h : Bank U a b l) (sub : U ⊆ V) : Bank V a b l := by
  intro z m
  filter_upwards [h z m] with x hx
  exact fun k => sub (hx k)

end
end PolygonDissection.Research.RowGraph.Secant
