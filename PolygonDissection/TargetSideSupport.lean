import PolygonDissection.TargetCornerGeometry
import PolygonDissection.CellOrientation
import PolygonDissection.CellKernelOrders

/-! Supporting-line geometry for the actual exterior boundary.
This is independent of a numbered kernel or a choice of raw boundary
representation. Draft pending build. -/
namespace PolygonDissection.TargetSideSupport
open Set GeometricSubdivision
open ProblemStatement (square)
open AffineSectorTransport CellOrientation

noncomputable section

/-- The midpoint of a boundary segment of a square is on a supporting
line. Strict inequalities would put it in an explicit open rectangle. -/
theorem square_frontier_side (s : ℝ) (p : Plane)
    (hp : p ∈ frontier (square s)) :
    p.1=0 ∨ p.1=s ∨ p.2=0 ∨ p.2=s := by
  have hc : IsClosed (square s) := by
    change IsClosed {p : Plane | 0≤p.1 ∧ p.1≤s ∧ 0≤p.2 ∧ p.2≤s}
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  rw [hc.frontier_eq] at hp
  by_contra hn
  push_neg at hn
  have h := hp.1
  change 0≤p.1 ∧ p.1≤s ∧ 0≤p.2 ∧ p.2≤s at h
  let U : Set Plane := {x | 0<x.1 ∧ x.1<s ∧ 0<x.2 ∧ x.2<s}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hsub : U ⊆ square s := by
    intro x hx
    exact ⟨hx.1.le,hx.2.1.le,hx.2.2.1.le,hx.2.2.2.le⟩
  have hm : p∈U := ⟨lt_of_le_of_ne h.1 hn.1.symm,
    lt_of_le_of_ne h.2.1 hn.2.1,
    lt_of_le_of_ne h.2.2.1 hn.2.2.1.symm,
    lt_of_le_of_ne h.2.2.2 hn.2.2.2⟩
  exact hp.2 (interior_maximal hsub hU hm)

/-- A straight boundary cell cannot cross a genuine corner in its
relative interior. One active affine constraint at the midpoint
forces both endpoints onto that same side. -/
theorem square_midpoint_side (s : ℝ) (a b : Plane)
    (ha : a∈square s) (hb : b∈square s)
    (hm : edgePoint a b (1/2)∈frontier (square s)) :
    (a.1=0 ∧ b.1=0) ∨ (a.1=s ∧ b.1=s) ∨
    (a.2=0 ∧ b.2=0) ∨ (a.2=s ∧ b.2=s) := by
  change 0≤a.1 ∧ a.1≤s ∧ 0≤a.2 ∧ a.2≤s at ha
  change 0≤b.1 ∧ b.1≤s ∧ 0≤b.2 ∧ b.2≤s at hb
  rcases square_frontier_side s _ hm with h|h|h|h
  · left
    change a.1+(1/2:ℝ)*(b.1-a.1)=0 at h
    exact ⟨by linarith [ha.1,hb.1],by linarith [ha.1,hb.1]⟩
  · right; left
    change a.1+(1/2:ℝ)*(b.1-a.1)=s at h
    exact ⟨by linarith [ha.2.1,hb.2.1],by linarith [ha.2.1,hb.2.1]⟩
  · right; right; left
    change a.2+(1/2:ℝ)*(b.2-a.2)=0 at h
    exact ⟨by linarith [ha.2.2.1,hb.2.2.1],by linarith [ha.2.2.1,hb.2.2.1]⟩
  · right; right; right
    change a.2+(1/2:ℝ)*(b.2-a.2)=s at h
    exact ⟨by linarith [ha.2.2.2,hb.2.2.2],by linarith [ha.2.2.2,hb.2.2.2]⟩

/-- An exterior-oriented cell has the whole convex target on its right.
Local orientation suffices: interpolate toward any target point,
using convexity and the openness of the existing left-side germ.
No global boundary winding or circle homeomorphism. -/
theorem convex_target_right (X P : Set Plane) (a b q : Plane)
    (hX : Convex ℝ X) (hdis : Disjoint X (interior P))
    (hm : edgePoint a b (1/2)∈X) (hq : q∈X)
    (hleft : SideAt P a b (edgePoint a b (1/2)) true) :
    signedLine a b q≤0 := by
  let p := edgePoint a b (1/2)
  obtain ⟨U,hU,hp,hside⟩ := hleft
  have hc : Continuous (edgePoint p q) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hopen : IsOpen ((edgePoint p q) ⁻¹' U) := hU.preimage hc
  have hzero : (0:ℝ)∈(edgePoint p q) ⁻¹' U := by
    change edgePoint p q 0∈U
    simpa [edgePoint,p] using hp
  obtain ⟨e,he,heU⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let t := min (e/2) (1/2:ℝ)
  have ht : 0<t := lt_min (by linarith) (by norm_num)
  have hte : t<e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht1 : t≤1 := le_trans (min_le_right _ _) (by norm_num)
  have hzU : edgePoint p q t∈U := by
    apply heU
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact hte
  have hzX : edgePoint p q t∈X := by
    have h := hX hm hq (show 0≤1-t by linarith) ht.le
      (show 1-t+t=1 by ring)
    have heq : (1-t) • p + t • q = edgePoint p q t := by
      apply Prod.ext
      · change (1-t)*p.1+t*q.1=p.1+t*(q.1-p.1)
        ring
      · change (1-t)*p.2+t*q.2=p.2+t*(q.2-p.2)
        ring
    rw [heq] at h
    exact h
  have hnot : edgePoint p q t∉interior P :=
    fun hz => Set.disjoint_left.mp hdis hzX hz
  have hline : signedLine a b (edgePoint p q t)≤0 := by
    apply le_of_not_gt
    intro hh
    exact hnot ((hside _ hzU).mpr hh)
  have hscale : signedLine a b (edgePoint p q t)=t*signedLine a b q := by
    dsimp [p,signedLine,det,edgePoint]
    ring
  rw [hscale] at hline
  by_contra! hn
  exact (not_lt_of_ge hline) (mul_pos ht hn)

/-- Once endpoints are on a square side, the sign against the centre
determines the clockwise order, with strict progress on that side. -/
theorem square_clockwise (a b : Plane) (hne : a≠b)
    (hside : (a.1=0 ∧ b.1=0) ∨ (a.1=1 ∧ b.1=1) ∨
      (a.2=0 ∧ b.2=0) ∨ (a.2=1 ∧ b.2=1))
    (h : signedLine a b (1/2,1/2)≤0) :
    (a.1=0 ∧ b.1=0 ∧ a.2<b.2) ∨
    (a.1=1 ∧ b.1=1 ∧ b.2<a.2) ∨
    (a.2=0 ∧ b.2=0 ∧ b.1<a.1) ∨
    (a.2=1 ∧ b.2=1 ∧ a.1<b.1) := by
  rcases hside with hs|hs|hs|hs
  · left
    have hd : a.2≠b.2 := fun he => hne (Prod.ext (hs.1.trans hs.2.symm) he)
    simp only [signedLine,det,hs.1,hs.2] at h
    exact ⟨hs.1,hs.2,by rcases lt_or_gt_of_ne hd with hh|hh <;> linarith⟩
  · right; left
    have hd : a.2≠b.2 := fun he => hne (Prod.ext (hs.1.trans hs.2.symm) he)
    simp only [signedLine,det,hs.1,hs.2] at h
    exact ⟨hs.1,hs.2,by rcases lt_or_gt_of_ne hd with hh|hh <;> linarith⟩
  · right; right; left
    have hd : a.1≠b.1 := fun he => hne (Prod.ext he (hs.1.trans hs.2.symm))
    simp only [signedLine,det,hs.1,hs.2] at h
    exact ⟨hs.1,hs.2,by rcases lt_or_gt_of_ne hd with hh|hh <;> linarith⟩
  · right; right; right
    have hd : a.1≠b.1 := fun he => hne (Prod.ext he (hs.1.trans hs.2.symm))
    simp only [signedLine,det,hs.1,hs.2] at h
    exact ⟨hs.1,hs.2,by rcases lt_or_gt_of_ne hd with hh|hh <;> linarith⟩


/-- The four actual corner points, independently of the raw indexing. -/
def SquareCorner (p : Plane) : Prop :=
  (p.1=0 ∨ p.1=1) ∧ (p.2=0 ∨ p.2=1)

def CWStep (a b : Plane) : Prop :=
    (a.1=0 ∧ b.1=0 ∧ a.2<b.2) ∨
    (a.1=1 ∧ b.1=1 ∧ b.2<a.2) ∨
    (a.2=0 ∧ b.2=0 ∧ b.1<a.1) ∨
    (a.2=1 ∧ b.2=1 ∧ a.1<b.1)

/-- Two successive clockwise side segments can change supporting side
only at a true corner. This composes through artificial raw vertices. -/
theorem cw_trans_noncorner (a b c : Plane) (hab : CWStep a b)
    (hbc : CWStep b c) (hm : ¬ SquareCorner b) : CWStep a c := by
  rcases hab with h|h|h|h <;> rcases hbc with k|k|k|k
  · exact Or.inl ⟨h.1,k.2.1,lt_trans h.2.2 k.2.2⟩
  · exfalso
    linarith [h.2.1,k.1]
  · exact (hm ⟨Or.inl h.2.1,Or.inl k.1⟩).elim
  · exact (hm ⟨Or.inl h.2.1,Or.inr k.1⟩).elim
  · exfalso
    linarith [h.2.1,k.1]
  · exact Or.inr (Or.inl ⟨h.1,k.2.1,lt_trans k.2.2 h.2.2⟩)
  · exact (hm ⟨Or.inr h.2.1,Or.inl k.1⟩).elim
  · exact (hm ⟨Or.inr h.2.1,Or.inr k.1⟩).elim
  · exact (hm ⟨Or.inl k.1,Or.inl h.2.1⟩).elim
  · exact (hm ⟨Or.inr k.1,Or.inl h.2.1⟩).elim
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,k.2.1,lt_trans k.2.2 h.2.2⟩))
  · exfalso
    linarith [h.2.1,k.1]
  · exact (hm ⟨Or.inl k.1,Or.inr h.2.1⟩).elim
  · exact (hm ⟨Or.inr k.1,Or.inr h.2.1⟩).elim
  · exfalso
    linarith [h.2.1,k.1]
  · exact Or.inr (Or.inr (Or.inr (⟨h.1,k.2.1,lt_trans h.2.2 k.2.2⟩)))

open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelIntervals CellKernelMarking CellKernelFaces CellKernelOrders

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}

/-- Midpoint belongs to the actual cell regardless of its orientation. -/
theorem directed_midpoint_mem (D : Data n v s Q) (d : Occurrence n s) :
    edgePoint (D.start d) (D.finish d) (1/2) ∈ occurrenceSet v s d := by
  let u := lower d.2.2
  let w := upper d.2.2
  have hw : u<w := d.2.2.property.1
  refine ⟨(u+w)/2,⟨by linarith,by linarith⟩,?_⟩
  unfold Data.start Data.finish directedStart directedEnd
  cases h : D.forward d.1
  · simp only [h,Bool.false_eq_true,if_false]
    change edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) ((u+w)/2) =
      edgePoint (edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) w)
        (edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) u) (1/2)
    rw [midpoint_raw,add_comm w u]
  · simp only [h,if_true]
    change edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) ((u+w)/2) =
      edgePoint (edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) u)
        (edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) w) (1/2)
    rw [midpoint_raw]

/-- Supply clockwise progress from the actual square raw data. -/
theorem raw_square_clockwise
    (D : Data n v s Q) (V : Finset Plane)
    (hb : ∀ i, frontier (Q i)= ⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier (square 1))
    (hdis : Disjoint (square 1) (interior (Q none)))
    (hclosed : IsClosed (square 1)) (hconv : Convex ℝ (square 1))
    (d : Occurrence n s) (ho : d.1=none) :
    CWStep (D.start d) (D.finish d) := by
  have hf := cell_boundary V hb hex d
  rw [ho,hfront] at hf
  have hm := hf (directed_midpoint_mem D d)
  have hst := hf (endpoint_membership D V hex d).1.1
  have hfn := hf (endpoint_membership D V hex d).2.1
  rw [hclosed.frontier_eq] at hst hfn
  have hmem := hm
  rw [hclosed.frontier_eq] at hmem
  have hg := D.left_germ d.1 d.2
  change SideAt (Q d.1) (D.start d) (D.finish d)
    (edgePoint (D.start d) (D.finish d) (1/2)) true at hg
  rw [ho] at hg
  have hr := convex_target_right (square 1) (Q none) (D.start d) (D.finish d)
    (1/2,1/2) hconv hdis hmem.1 (by norm_num [square]) hg
  exact square_clockwise _ _ (D.nondegenerate d.1 d.2)
    (square_midpoint_side 1 _ _ hst.1 hfn.1 hm) hr

/-- Suppression of degree-two vertices preserves the actual geometric
side direction because every genuine corner is retained. -/
theorem square_run_clockwise (D : Data n v s Q) (R : Plane → Prop)
    (hcorner : ∀ p, SquareCorner p → R p)
    (hraw : ∀ d, d.1=none → CWStep (D.start d) (D.finish d))
    {u w : Occurrence n s} {k : ℕ} (h : Run D R u w k)
    (hu : u.1=none) : CWStep (D.start u) (D.finish w) := by
  induction h with
  | single u => exact hraw u hu
  | @step u w k hmid tail ih =>
    have h' := ih (show (D.phi u).1=none from hu)
    rw [D.phi_endpoint] at h'
    exact cw_trans_noncorner _ _ _ (hraw u hu) h'
      (fun hc => hmid (hcorner _ hc))

/-- The very same exterior word used for leaf numbering advances
counterclockwise along one true square side at every step. -/
theorem square_word_clockwise_reverse (D : Data n v s Q) (corners : Finset Plane)
    (hcorner : ∀ p, SquareCorner p → p∈corners)
    (hhit : ∀ i, ∃ b : FaceCell (s i), keep D corners (D.start ⟨i,b⟩))
    (hraw : ∀ d, d.1=none → CWStep (D.start d) (D.finish d))
    (a : Retained D (keep D corners)) (ha : a.val.1=none)
    (j : Fin (faceSet D (keep D corners) none).card) :
    let k : Fin (faceSet D (keep D corners) none).card :=
      ⟨(j.val+1)%(faceSet D (keep D corners) none).card,
        Nat.mod_lt _ (Finset.card_pos.mpr ⟨a,(mem_faceSet D (keep D corners) none a).mpr ha⟩)⟩
    let e := reverseFaceOrder D (keep D corners) hhit (keep_degree_two D corners) none a ha
    CWStep (D.start (e k).val.val) (D.start (e j).val.val) := by
  dsimp only
  let k : Fin (faceSet D (keep D corners) none).card :=
    ⟨(j.val+1)%(faceSet D (keep D corners) none).card,
      Nat.mod_lt _ (Finset.card_pos.mpr ⟨a,(mem_faceSet D (keep D corners) none a).mpr ha⟩)⟩
  let e := reverseFaceOrder D (keep D corners) hhit (keep_degree_two D corners) none a ha
  let u := (e k).val
  have ho : u.val.1=none := (mem_faceSet D (keep D corners) none u).mp (e k).property
  have hrun := square_run_clockwise D (keep D corners)
    (fun p hp => Or.inl (hcorner p hp)) hraw (interval_spec D (keep D corners) hhit u.val).1 ho
  have hs := reverseFaceOrder_step D (keep D corners) hhit (keep_degree_two D corners) none a ha j
  have he : (CellKernelFaces.next D (keep D corners) hhit u).val =
      D.phi (intervalLast D (keep D corners) hhit u.val) :=
    kernel_successor D (keep D corners) hhit u
  have hfin : D.start (e j).val.val = D.finish (intervalLast D (keep D corners) hhit u.val) := by
    change CellKernelFaces.next D (keep D corners) hhit u = (e j).val at hs
    rw [← hs,he,D.phi_endpoint]
  change CWStep (D.start u.val) (D.start (e j).val.val)
  rw [hfin]
  exact hrun


/-- Counterclockwise perimeter coordinate anchored at (0,0).
It is only used on the boundary; no continuity at the wrap is asserted. -/
def squareKey (p : Plane) : ℝ :=
  if p.2=0 then p.1 else if p.1=1 then 1+p.2
  else if p.2=1 then 3-p.1 else 4-p.2

theorem key_bottom (p : Plane) (h : p.2=0) : squareKey p=p.1 := by
  simp [squareKey,h]

theorem key_right (p : Plane) (h : p.1=1) : squareKey p=1+p.2 := by
  by_cases h0 : p.2=0 <;> simp [squareKey,h,h0]

theorem key_top (p : Plane) (h : p.2=1) : squareKey p=3-p.1 := by
  by_cases h1 : p.1=1 <;> norm_num [squareKey,h,h1]

theorem key_left (p : Plane) (h : p.1=0) (h0 : p.2≠0) :
    squareKey p=4-p.2 := by
  by_cases h1 : p.2=1 <;> norm_num [squareKey,h,h0,h1]

/-- Every counterclockwise side step strictly increases the perimeter
coordinate unless its endpoint is the chosen wrap corner. -/
theorem key_increases (p q : Plane) (hp : p∈square 1) (hq : q∈square 1)
    (h : CWStep q p) (hn : q≠(0,0)) : squareKey p<squareKey q := by
  change 0≤p.1 ∧ p.1≤1 ∧ 0≤p.2 ∧ p.2≤1 at hp
  rcases h with h|h|h|h
  · have hq0 : q.2≠0 := fun he => hn (Prod.ext h.1 he)
    have hp0 : p.2≠0 := by
      intro he
      have hqpos : 0≤q.2 := hq.2.2.1
      linarith [h.2.2]
    rw [key_left p h.2.1 hp0,key_left q h.1 hq0]
    linarith [h.2.2]
  · rw [key_right p h.2.1,key_right q h.1]
    linarith [h.2.2]
  · rw [key_bottom p h.2.1,key_bottom q h.1]
    exact h.2.2
  · rw [key_top p h.2.1,key_top q h.1]
    linarith [h.2.2]

/-- A simple cyclic boundary list with the above side-step property,
anchored at the origin, is in strictly increasing geometric perimeter
order before wrapping. This avoids comparing two rotation systems. -/
theorem square_keys_strict {m : ℕ} (p : Fin m → Plane)
    (hm : 0 < m) (hanchor : p ⟨0,hm⟩=(0,0))
    (hinj : Function.Injective p)
    (hmem : ∀ i, p i∈square 1)
    (hstep : ∀ (i : Fin m) (hi : i.val+1< m), CWStep (p ⟨i.val+1,hi⟩) (p i)) :
    StrictMono (fun i => squareKey (p i)) := by

  have hs (i : Fin m) (hj : i.val+1< m) :
      squareKey (p i)<squareKey (p ⟨i.val+1,hj⟩) := by
    have hn : p ⟨i.val+1,hj⟩≠(0,0) := by
      intro he
      have he' : (⟨i.val+1,hj⟩ : Fin m)=⟨0,hm⟩ :=
        hinj (he.trans hanchor.symm)
      have hv := congrArg Fin.val he'
      change i.val+1=0 at hv
      omega
    exact key_increases _ _ (hmem _) (hmem _) (hstep i hj) hn
  intro i j hij
  have hij' : i.val<j.val := hij
  have hc (d : Nat) (hd : i.val+d+1< m) :
      squareKey (p i)<squareKey (p ⟨i.val+d+1,hd⟩) := by
    induction d with
    | zero => simpa only [Nat.add_zero] using hs i (by omega)
    | succ d ih =>
      have hprev : i.val+d+1< m := by omega
      have hnext := hs ⟨i.val+d+1,hprev⟩ (by
        change i.val+d+1+1< m
        omega)
      exact lt_trans (ih hprev) hnext
  let d := j.val-i.val-1
  have hd : i.val+d+1< m := by dsimp [d]; omega
  have he : (⟨i.val+d+1,hd⟩ : Fin m)=j := by
    apply Fin.ext
    dsimp [d]
    omega
  simpa only [he] using hc d hd


/-- Actual exterior-word order, not an independently sorted list.
The origin anchor and injective start/owner map suffice to transfer
the scalar monotonicity to the existing numbering. -/
theorem actual_square_word_keys_strict (D : Data n v s Q) (corners : Finset Plane)
    (hcorner : ∀ p, SquareCorner p → p∈corners)
    (hhit : ∀ i, ∃ b : FaceCell (s i), keep D corners (D.start ⟨i,b⟩))
    (hraw : ∀ d, d.1=none → CWStep (D.start d) (D.finish d))
    (hmem : ∀ d, d.1=none → D.start d∈square 1)
    (a : Retained D (keep D corners)) (ha : a.val.1=none)
    (hanchor : D.start a.val=(0,0)) :
    StrictMono (fun j : Fin (faceSet D (keep D corners) none).card =>
      squareKey (D.start (reverseFaceOrder D (keep D corners) hhit
        (keep_degree_two D corners) none a ha j).val.val)) := by
  let e := reverseFaceOrder D (keep D corners) hhit (keep_degree_two D corners) none a ha
  have hm : 0<(faceSet D (keep D corners) none).card :=
    Finset.card_pos.mpr ⟨a,(mem_faceSet D (keep D corners) none a).mpr ha⟩
  have hzero : (e ⟨0,hm⟩).val=a := by
    exact FiniteCycleOrder.numbering_zero _ _ _ _ _
  have ho (j : Fin (faceSet D (keep D corners) none).card) :
      (e j).val.val.1=none :=
    (mem_faceSet D (keep D corners) none (e j).val).mp (e j).property
  apply square_keys_strict (fun j => D.start (e j).val.val) hm
  · rw [hzero,hanchor]
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact CellKernelCount.same_start_owner D _ _ hij ((ho i).trans (ho j).symm)
  · intro i
    exact hmem _ (ho i)
  · intro i hi
    have h := square_word_clockwise_reverse D corners hcorner hhit hraw a ha i
    dsimp only at h
    have he : (⟨(i.val+1)%(faceSet D (keep D corners) none).card,Nat.mod_lt _ hm⟩ :
      Fin (faceSet D (keep D corners) none).card)=⟨i.val+1,hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [he] at h
    exact h

theorem square_corner_keys :
    squareKey (0,0)=0 ∧ squareKey (1,0)=1 ∧
    squareKey (1,1)=2 ∧ squareKey (0,1)=3 := by
  norm_num [squareKey]

end
end PolygonDissection.TargetSideSupport
