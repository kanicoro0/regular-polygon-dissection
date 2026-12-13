import PolygonDissection.LeafProjectedRigidFaces

/-! A signed edge valuation can be nonlinear across directions. Real
homogeneity on each line suffices to ignore all straight subdivisions. -/
namespace PolygonDissection.LeafDirectionalBoundary
open Set ProblemStatement LeafRawPlacement LeafRigidCorners LeafProjectedArea
open CellOwnerWitness LeafCornerOccurrences LeafTrueRuns LeafTruePermutation CellProjectedAreaReadout
open LeafActualCongruence LeafRigidOrientation CommonEdgeOwners
open scoped BigOperators Classical
noncomputable section

structure Valuation where
  val : Plane → ℝ
  scale : ∀ (k : ℝ) (v : Plane), val (k • v) = k * val v

def chord (F : Valuation) (p q : Plane) := F.val (q - p)

theorem reverse (F : Valuation) (p q : Plane) : chord F q p = -chord F p q := by
  have h := F.scale (-1) (q-p)
  simpa [chord] using h

theorem prune_chord (F : Valuation) (p q r : Plane) (k : ℝ)
    (hx : r.1-p.1 = k*(q.1-p.1)) (hy : r.2-p.2 = k*(q.2-p.2)) :
    chord F p q = chord F p r - chord F q r := by
  have h : r-p = k • (q-p) := Prod.ext hx hy
  have h' : r-q = (k-1) • (q-p) := by
    apply Prod.ext <;> change _-_ = (k-1)*(_-_)
    · linarith only [hx]
    · linarith only [hy]
  simp only [chord,h,h',F.scale]; ring

variable {A : Type*} [Fintype A] {Q U : Option A → Set Plane}
variable (w : Raw Q)
def face (F : Valuation) (i : Option A) : ℝ :=
  ∑ d : FaceStops w i, chord F (w.edges.p d.val) (w.edges.q d.val)

def edgeFace (V : Plane → Plane → ℝ) (i : Option A) : ℝ :=
  ∑ d : FaceStops w i, V (w.edges.p d.val) (w.edges.q d.val)

theorem balance_rule (V : Plane → Plane → ℝ) (rev : ∀ p q, V q p = -V p q)
    (flat : ∀ p q r : Plane, ∀ k : ℝ, r.1-p.1=k*(q.1-p.1) → r.2-p.2=k*(q.2-p.2) →
      V p q = V p r - V q r) :
    edgeFace w V none + ∑ i, edgeFace w V (some i) = 0 := by
  classical
  let D := w.data
  let R := fun i p => trueCorner (Q i) p
  let raw (a : Occurrence w.n w.s) := V (D.start a) (D.finish a)
  let coarse (a : Occurrence w.n w.s) := V (D.start a) (firstFinish D R (true_owner_hits w) a)
  let stop (a : Occurrence w.n w.s) := decide (R a.1 (D.start a))
  have sum0 : (∑ a, raw a) = 0 := by
    let e : Equiv.Perm (Occurrence w.n w.s) := ⟨D.twin,D.twin,D.twin_involutive,D.twin_involutive⟩
    have anti (a) : raw (e a) = - raw a := by
      change V (D.start (D.twin a)) (D.finish (D.twin a)) = _
      have hp : D.start (D.twin a) = D.finish a := (D.twin_reverse a).1
      have hq : D.finish (D.twin a) = D.start a := (D.twin_reverse a).2
      rw [hp,hq]; exact rev _ _
    have he := Equiv.sum_comp e raw
    simp_rw [anti] at he
    rw [Finset.sum_neg_distrib] at he; linarith
  have hpr := AreaSuccessorPrune.sum_prune D.phi stop raw coarse (by
    intro a
    cases h : stop (D.phi a)
    · have hs := of_decide_eq_false h
      have he := finish_of_skip D R (true_owner_hits w) a hs
      obtain ⟨k,hr,_⟩ := first_spec D R (true_owner_hits w) a
      obtain ⟨c,_,hc,hd,_⟩ := LeafTrueRunSegments.trueRun_chord D w.vertices w.size w.distinct
        w.boundary w.intersections w.exactParams w.vertex_mem a.1 hr rfl
      simp only [Bool.false_eq_true,if_false,coarse,raw,D.phi_endpoint,← he]
      exact flat _ _ _ c hc hd
    · change decide (R (D.phi a).1 (D.start (D.phi a))) = true at h
      have he := finish_of_stop D R (true_owner_hits w) a (of_decide_eq_true h)
      simp only [if_true,sub_zero,coarse,raw,he,D.phi_endpoint])
  let value (d : Corner D) := V (w.edges.p d) (w.edges.q d)
  have value_eq (d : Corner D) : value d = coarse d.val := by
    unfold coarse value
    rw [finish_at_true_corner D R (true_owner_hits w) d rfl]
    rfl
  rw [← Fintype.sum_option]
  change (∑ i, ∑ d : FaceStops w i, value d.val) = 0
  rw [Fintype.sum_fiberwise (fun d : Corner D => d.val.1) value]
  simp_rw [value_eq]
  let stops := Finset.univ.filter (fun a : Occurrence w.n w.s => R a.1 (D.start a))
  rw [← Finset.sum_subtype stops (fun a => by simp [stops,R]) coarse,Finset.sum_filter]
  simpa only [sum0,stop,decide_eq_true_eq] using hpr.symm

theorem balance (F : Valuation) : face w F none + ∑ i, face w F (some i) = 0 :=
  balance_rule w (chord F) (reverse F) (prune_chord F)

/-- Only the actual motion of each owner matters. Reversing boundary order
is accounted for before applying the valuation. -/
def transports (F G : Valuation) (f : RigidMotion) : Prop := ∀ p q,
  (if orientation f = 1 then chord G (f.toEquiv p) (f.toEquiv q)
   else chord G (f.toEquiv q) (f.toEquiv p)) = chord F p q

def transportsOn (F G : Valuation) (f : RigidMotion) (i : Option A) : Prop :=
  ∀ x : FaceStops w i, let p := w.edges.p x.val; let q := w.edges.q x.val
    (if orientation f = 1 then chord G (f.toEquiv p) (f.toEquiv q)
     else chord G (f.toEquiv q) (f.toEquiv p)) = chord F p q

theorem transport_rule (s : Raw U) (V W : Plane → Plane → ℝ) (f : RigidMotion) (i j : Option A)
    (cw : ∀ k, IsClosed (Q k)) (rw' : ∀ k, closure (interior (Q k)) = Q k)
    (cs : ∀ k, IsClosed (U k)) (rs : ∀ k, closure (interior (U k)) = U k)
    (hf : f.toEquiv '' Q i = U j) (move : ∀ x : FaceStops w i,
      (if orientation f = 1 then W (f.toEquiv (w.edges.p x.val)) (f.toEquiv (w.edges.q x.val))
       else W (f.toEquiv (w.edges.q x.val)) (f.toEquiv (w.edges.p x.val))) =
          V (w.edges.p x.val) (w.edges.q x.val)) :
    edgeFace s W j = edgeFace w V i := by
  let E := onOwner w i
  let T := onOwner s j
  let e := congrEquiv E T (fun _ => f) (fun _ => hf)
  unfold edgeFace
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  have hy := (matchFun_spec E T (fun _ => f) (fun _ => hf) x).2
  have own : f.toEquiv '' Q x.val.val.1 = U (e x).val.val.1 := by rw [x.property,(e x).property,hf]
  have ends := LeafTrueEdgeSide.oriented_ends w cw rw' s x.val (e x).val f cs rs own hy
  have h := move x
  by_cases ho : orientation f = 1
  · rw [if_pos ho] at ends h
    exact (congrArg (fun z : Plane × Plane => W z.1 z.2) ends).trans h
  · rw [if_neg ho] at ends h
    exact (congrArg (fun z : Plane × Plane => W z.1 z.2) ends).trans h

theorem transport_on (s : Raw U) (F G : Valuation) (f : RigidMotion) (i j : Option A)
    (cw : ∀ k, IsClosed (Q k)) (rw' : ∀ k, closure (interior (Q k)) = Q k)
    (cs : ∀ k, IsClosed (U k)) (rs : ∀ k, closure (interior (U k)) = U k)
    (hf : f.toEquiv '' Q i = U j) (move : transportsOn w F G f i) :
    face s G j = face w F i :=
  transport_rule w s (chord F) (chord G) f i j cw rw' cs rs hf move

theorem transport (s : Raw U) (F G : Valuation) (f : RigidMotion) (i j : Option A)
    (cw : ∀ k, IsClosed (Q k)) (rw' : ∀ k, closure (interior (Q k)) = Q k)
    (cs : ∀ k, IsClosed (U k)) (rs : ∀ k, closure (interior (U k)) = U k)
    (hf : f.toEquiv '' Q i = U j) (move : transports F G f) :
    face s G j = face w F i :=
  transport_on w s F G f i j cw rw' cs rs hf (fun x => move _ _)

end
end PolygonDissection.LeafDirectionalBoundary
#print axioms PolygonDissection.LeafDirectionalBoundary.balance
#print axioms PolygonDissection.LeafDirectionalBoundary.transport
