import PolygonDissection.CellBoundaryTrueReadout
import PolygonDissection.LeafRealPieces
import PolygonDissection.LeafAngleDemand

/-! The missing reindexing between the actual EdgeSystem used by C
and the SAME raw-corner sum used by CellBoundaryTrueReadout.
No new true-edge enumeration or choice of an orientation.
Stage alongside the existing geometry adapter, not as a replacement. -/
namespace PolygonDissection.LeafBoundaryRawReadout
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open LeafActualCongruence LeafRealPieces CellBoundaryTrueReadout
open GeometricSubdivision CellOwnerWitness CellFaceOrder DirectedCells
open CellKernelCount CellKernelIntervals
open scoped BigOperators
noncomputable section
open scoped Classical

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
variable (D : Data n v s Q)
variable (E : EdgeSystem Q (Corner D))
variable (ho : ∀ c, E.owner c = c.val.1)
variable (hp : ∀ c, E.p c = D.start c.val)
variable (hq : ∀ c, E.q c = D.start (nextTrue D c).val)

abbrev Real := RealEdges E (Option.some : A → Option A)

def realTrueEquiv : Real D E ≃ RealTrue D where
  toFun x := ⟨x.val,by
    obtain ⟨i,hi⟩ := x.property
    rw [← ho x.val,hi]
    simp⟩
  invFun c := ⟨c.val,by
    cases h : c.val.val.1 with
    | none => exact (c.property h).elim
    | some i => exact ⟨i,(ho c.val).trans h⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

variable {M : Type*} [AddCommMonoid M]
variable (W : Plane → Plane → M)
variable [Fintype (Real D E)] [Fintype (RealTrue D)]

include ho hp hq in
theorem edge_sum :
    (∑ x : Real D E, W ((piecesOnly E).p x) ((piecesOnly E).q x)) =
      ∑ c : RealTrue D, W (D.start c.val.val)
        (D.start (nextTrue D c.val).val) := by
  apply Fintype.sum_equiv (realTrueEquiv D E ho)
  intro x
  change W (E.p x.val) (E.q x.val) =
    W (D.start x.val.val) (D.start (nextTrue D x.val).val)
  rw [hp,hq]

variable (K : Plane → Prop)
variable (hhit : ∀ i, ∃ b : FaceCell (s i), K (D.start ⟨i,b⟩))
variable (hdeg : ∀ d, ¬ K (D.start d) → degree D (D.start d)=2)
variable (hkeep : ∀ d : Occurrence n s, d.1 ≠ none →
  trueCorner (Q d.1) (D.start d) → K (D.start d))

local notation "H" => Retained D K
local notation "N" => CellKernelFaces.next D K hhit

variable [retainedFintype : Fintype (Retained D K)] [Fintype (KeptTrue D K)]

include ho hp hq hkeep hdeg in
/-- The exact true-edge sum on the actual real EdgeSystem equals
the real-stop term of the existing retained successor correction.
No leaf occurrence list appears. The short readout hypothesis
is supplied by the at-most-two actual flat occurrences. -/
theorem real_stop_sum
    (hthree : ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true) :
    (∑ x : Real D E, W ((piecesOnly E).p x) ((piecesOnly E).q x)) =
      ∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else if stop D K a then
        W (D.start a.val)
          (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
            (fun c : H => D.start c.val) (stop D K) a)
        else 0 := by
  classical
  rw [edge_sum D E ho hp hq W,
    true_sum D K hhit hdeg hkeep W hthree]
  let P := fun a : H => a.val.1≠none ∧
    trueCorner (Q a.val.1) (D.start a.val)
  let G := fun a : H => W (D.start a.val)
    (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
      (fun c : H => D.start c.val) (stop D K) a)
  have hsub : (∑ a : KeptTrue D K, G a.val) =
      ∑ a ∈ Finset.univ.filter P, G a := by
    symm
    apply Finset.sum_bij (fun a ha => (⟨a,(Finset.mem_filter.mp ha).2⟩ : KeptTrue D K))
    · intro a ha
      exact Finset.mem_univ _
    · intro a ha b hb h
      exact congrArg Subtype.val h
    · intro a ha
      exact ⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property⟩,Subtype.ext rfl⟩
    · intro a ha
      rfl
  change (∑ a : KeptTrue D K, G a.val) =
    ∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else if stop D K a then G a else 0
  rw [hsub,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : a.val.1=none
  · simp [P,he]
  · by_cases ht : trueCorner (Q a.val.1) (D.start a.val)
    · simp [P,he,ht,(stop_real D K a he).mpr ht]
    · have hs : stop D K a=false := by
        cases hs : stop D K a
        · rfl
        · exact False.elim (ht ((stop_real D K a he).mp hs))
      simp [P,he,ht,hs]

/-- An augmentation with no new exterior stops preserves every
exterior interval, including both endpoints and its actual owner. -/
theorem exterior_intervalLast_eq
    (R : Plane → Prop) (hR : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
    (hsub : ∀ p, R p → K p)
    (hold : ∀ d : Occurrence n s, d.1 = none → K (D.start d) → R (D.start d))
    (a : H) (ha : a.val.1 = none) :
    intervalLast D K hhit a.val = intervalLast D R hR a.val := by
  have lift {b l : Occurrence n s} {k : ℕ} (hr : Run D R b l k)
      (hb : b.1 = none) : Run D K b l k := by
    induction hr with
    | single b => exact Run.single b
    | @step b l k hmid tail ih =>
      apply Run.step _ (ih hb)
      intro hk
      exact hmid (by
        rw [← D.phi_endpoint]
        exact hold (D.phi b) hb (by rwa [D.phi_endpoint]))
  have h := interval_spec D R hR a.val
  have h' := interval_spec D K hhit a.val
  exact (interval_unique D K h'.1 h'.2 (lift h.1 ha) (hsub _ h.2)).1

/-- On the exterior the augmentation test reduces to old retention.
The angle budget needs to be supplied only at the exterior dart. -/
theorem keep_of_augmented_exterior
    (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (V : Finset Plane) (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (e : Occurrence n s) (he : e.1 = none)
    [Fintype (CellAngularFiber.Fiber D (D.start e))]
    (hbudget :
      (∑ x ∈ LeafAngleDemand.trueSectors D (D.start e),
        CellAngleAccounting.shifted (CellAngularFiber.sectorAngle D (D.start e) x)) =
      ((12 - 6 * (degree D (D.start e) : ℤ) - (if D.start e ∈ corners then c else 0) : ℤ) : ℝ)) :
    CellBoundaryChain.augmented D corners (D.start e) →
      CellKernelMarking.keep D corners (D.start e) := by
  rintro (h | ⟨d, hp, hd, ht⟩)
  · exact h
  · exact LeafAngleDemand.keep_of_exterior_true D V hn hv hb hs hex hvmem corners
      (D.start e) ⟨e, rfl⟩ ⟨d, hp⟩ he hd ht c hc hbudget

/-- Any non-stop dart of the augmented system already starts at an
old retained point. In particular new ordinary bends cannot
contribute to the flat correction. -/
theorem keep_of_augmented_nonstop
    (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (V : Finset Plane) (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (a : Retained D (CellBoundaryChain.augmented D corners))
    [Fintype (CellAngularFiber.Fiber D (D.start a.val))]
    (hbudget :
      (∑ x ∈ LeafAngleDemand.trueSectors D (D.start a.val),
        CellAngleAccounting.shifted (CellAngularFiber.sectorAngle D (D.start a.val) x)) =
      ((12 - 6 * (degree D (D.start a.val) : ℤ) -
        (if D.start a.val ∈ corners then c else 0) : ℤ) : ℝ))
    (hstop : stop D (CellBoundaryChain.augmented D corners) a = false) :
    CellKernelMarking.keep D corners (D.start a.val) := by
  by_contra h
  have hd := CellKernelMarking.keep_degree_two D corners a.val h
  have hmark : D.start a.val ∉ corners := fun hm => h (Or.inl hm)
  have hz : (∑ x ∈ LeafAngleDemand.trueSectors D (D.start a.val),
      CellAngleAccounting.shifted (CellAngularFiber.sectorAngle D (D.start a.val) x)) = 0 := by
    rw [hbudget]
    norm_num [hd, hmark]
  rcases a.property with hk | ⟨d, hp, hr, ht⟩
  · exact h hk
  · have ht' := LeafAngleDemand.ordinary_true_all D V hn hv hb hs hex hvmem
      (D.start a.val) hd hz ⟨d,hp⟩ hr ht ⟨a.val,rfl⟩
    exact Bool.noConfusion (((stop_real D (CellBoundaryChain.augmented D corners) a ht'.1).mpr
      ht'.2).symm.trans hstop)

section ModTwo

variable (w : Plane → Plane → ZMod 2)

def outerWeight : ZMod 2 :=
  ∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then
    CellBoundaryChain.intervalWeight D K hhit id w a else 0

def flatWeight : ZMod 2 :=
  ∑ a ∈ (@Finset.univ H retainedFintype), if stop D K a then 0 else
    CellBoundaryChain.correction w
      (D.start ((facePerm D K hhit hdeg).symm a).val)
      (D.start a.val)
      (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
        (fun c : H => D.start c.val) (stop D K) a)

include ho hp hq hkeep hdeg in
/-- Consume the existing actual reversal cancellation and successor
telescope, after reindexing only the SAME raw true starts. The result
is the actual EdgeSystem boundary identity for one placement, with
all exterior occurrences retained and one term per flat occurrence.
The symmetric weight can be the tagged actual VD anchor indicator.
No exact leaf count or I matching is used. -/
theorem true_eq_outer_add_flat
    (hw : ∀ a b, w a b=w b a)
    (hthree : ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true) :
    (∑ x : Real D E, w ((piecesOnly E).p x) ((piecesOnly E).q x)) =
      outerWeight D K hhit w + flatWeight D K hhit hdeg w := by
  classical
  let p := fun a : H => D.start a.val
  let e := facePerm D K hhit hdeg
  let t := CellBoundaryChain.shortFinish e p (stop D K)
  let C := CellBoundaryChain.intervalWeight D K hhit id w
  let O := outerWeight D K hhit w
  let F := flatWeight D K hhit hdeg w
  let B := ∑ x : Real D E, w ((piecesOnly E).p x) ((piecesOnly E).q x)
  have hc (a : H) : C a = w (p a) (p (e a)) := by
    change w (D.start a.val) (D.finish (intervalLast D K hhit a.val)) =
      w (D.start a.val) (D.start (N a).val)
    rw [next_point D K hhit]
  have hsplit : (∑ a : H, C a) =
      (∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else C a) + O := by
    unfold O outerWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val.1=none <;> simp [ha,C]
  have hzero : (∑ a : H, C a)=0 := by
    rw [hsplit]
    have h := CellBoundaryChain.real_eq_exterior D K hhit hdeg id w hw
    change (∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else C a)=O at h
    rw [h,CellBoundaryChain.double_zero]
  have hout (a : H) (ha : a.val.1=none) :
      stop D K a=true ∧ w (p a) (t a)=C a := by
    have hn : (N a).val.1=none := (CellKernelFaces.next_owner D K hhit a).trans ha
    have hs : stop D K (e a)=true := by
      change stop D K (N a)=true
      simp [stop,hn]
    refine ⟨by simp [stop,ha],?_⟩
    change w (p a) (CellBoundaryChain.shortFinish e p (stop D K) a)=C a
    rw [CellBoundaryChain.shortFinish_stop e p (stop D K) a hs, hc]
  have hb : B = ∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else
      if stop D K a then w (p a) (t a) else 0 :=
    real_stop_sum D E ho hp hq w K hhit hdeg hkeep hthree
  have hall : (∑ a ∈ (@Finset.univ H retainedFintype), if stop D K a then w (p a) (t a) else 0)=B+O := by
    rw [hb]
    unfold O outerWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val.1=none
    · obtain ⟨hs,he⟩ := hout a ha
      simp [ha,hs,he,C]
    · simp [ha,C]
  have ht := CellBoundaryChain.correction_at_flat e p (stop D K) w hthree
  change (∑ a ∈ (@Finset.univ H retainedFintype), if stop D K a then w (p a) (t a) else 0)=
    (∑ a : H, w (p a) (p (e a)))+F at ht
  simp_rw [← hc] at ht
  rw [hall,hzero,zero_add] at ht
  change B=O+F
  calc
    B = (B+O)+O := by rw [add_assoc,CellBoundaryChain.double_zero,add_zero]
    _ = F+O := by rw [ht]
    _ = O+F := add_comm _ _

/-- With exactly one flat occurrence, the two-flat hypothesis
in shortFinish is vacuous: two successive flat darts would
force a fixed point of next at the flat occurrence. -/
theorem one_flat_three (d : H)
    (hu : ∀ a : H, stop D K a=false → a=d)
    (hne : N d ≠ d) :
    ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true := by
  intro c h1 h2
  have he := hu (N c) h1
  have he' := hu (N (N c)) h2
  exact (hne (by simpa only [he] using he')).elim

/-- No global face-cycle enumeration: the actual unique flat
dart contributes once, with its actual predecessor and successor.
Both selected arm landing points are then supplied by geometry. -/
theorem one_flat_weight (d : H)
    (hd : stop D K d=false)
    (hu : ∀ a : H, stop D K a=false → a=d)
    (hne : N d ≠ d) :
    flatWeight D K hhit hdeg w =
      CellBoundaryChain.correction w
        (D.start ((facePerm D K hhit hdeg).symm d).val)
        (D.start d.val) (D.start (N d).val) := by
  classical
  have ht : stop D K (N d)=true := by
    cases he : stop D K (N d)
    · exact (hne (hu _ he)).elim
    · rfl
  unfold flatWeight
  rw [Finset.sum_eq_single d]
  · rw [hd]
    simp only [Bool.false_eq_true,if_false]
    rw [CellBoundaryChain.shortFinish_stop _ _ _ d ht] <;> rfl
  · intro a _ ha
    have hs : stop D K a=true := by
      cases he : stop D K a
      · exact (ha (hu a he)).elim
      · rfl
    simp [hs]
  · simp

/-- On a no-flat placement every real retained occurrence is
a stop, so the correction sum vanishes. -/
theorem no_flat_weight (h : ∀ a : H, stop D K a=true) :
    flatWeight D K hhit hdeg w=0 := by
  simp [flatWeight,h]

include hdeg in
/-- A symmetric exterior weight which is a vertex coboundary
has zero total. The exterior permutation is the restriction of
the SAME face successor (owner preserved). No word, cardinality,
cyclic numbering, or endpoint-pair deduplication is required. -/
theorem outer_zero_of_potential (g : Plane → ZMod 2)
    (hpot : ∀ a : H, a.val.1=none →
      w (D.start a.val) (D.finish (intervalLast D K hhit a.val)) =
        g (D.start a.val)+g (D.finish (intervalLast D K hhit a.val))) :
    outerWeight D K hhit w = 0 := by
  classical
  let e := facePerm D K hhit hdeg
  let G : H → ZMod 2 := fun a =>
    if a.val.1=none then g (D.start a.val) else 0
  have he (a : H) : (e a).val.1=a.val.1 :=
    CellKernelFaces.next_owner D K hhit a
  have hp (a : H) : D.start (e a).val =
      D.finish (intervalLast D K hhit a.val) :=
    next_point D K hhit a
  calc
    outerWeight D K hhit w = ∑ a : H, (G a+G (e a)) := by
      unfold outerWeight
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a.val.1=none
      · simp [CellBoundaryChain.intervalWeight,G,ha,he a,hp a,hpot a ha]
      · simp [G,ha,he a]
    _ = (∑ a : H, G a)+(∑ a : H, G (e a)) := Finset.sum_add_distrib
    _ = 0 := by rw [Equiv.sum_comp e G,CellBoundaryChain.double_zero]

theorem outer_zero_of_pointwise
    (hz : ∀ a : H, a.val.1=none →
      w (D.start a.val) (D.finish (intervalLast D K hhit a.val))=0) :
    outerWeight D K hhit w=0 := by
  classical
  unfold outerWeight
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a.val.1=none
  · simp [ha,CellBoundaryChain.intervalWeight,hz a ha]
  · simp [ha]

include hdeg in
/-- For an anchor indicator that takes value one at every target corner,
alternating corner/noncorner incidence cancels the exterior sum. -/
theorem outer_zero_of_corner_alternation
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 1)
    (hinc : ∀ a : H, a.val.1 = none →
      let p := D.start a.val
      let q := D.finish (intervalLast D K hhit a.val)
      (corner p ∧ ¬ corner q) ∨ (¬ corner p ∧ corner q)) :
    outerWeight D K hhit (fun p q => χ p * χ q) = 0 := by
  classical
  apply outer_zero_of_potential D K hhit hdeg _ (fun p => if corner p then 0 else χ p)
  intro a ha
  obtain h | h := hinc a ha
  · simp [h.1, h.2, hχ _ h.1]
  · simp [h.1, h.2, hχ _ h.2]

/-- When the anchor misses every target corner, meeting a corner at
either endpoint is sufficient for a zero exterior contribution. -/
theorem outer_zero_of_corner_incidence
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 0)
    (hinc : ∀ a : H, a.val.1 = none →
      corner (D.start a.val) ∨ corner (D.finish (intervalLast D K hhit a.val))) :
    outerWeight D K hhit (fun p q => χ p * χ q) = 0 := by
  apply outer_zero_of_pointwise D K hhit
  intro a ha
  obtain h | h := hinc a ha
  · rw [hχ _ h, zero_mul]
  · rw [hχ _ h, mul_zero]

include ho hp hq hkeep hdeg in
theorem true_sum_zero_of_corner_alternation
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 1)
    (hinc : ∀ a : H, a.val.1 = none →
      let p := D.start a.val
      let q := D.finish (intervalLast D K hhit a.val)
      (corner p ∧ ¬ corner q) ∨ (¬ corner p ∧ corner q))
    (hstop : ∀ a : H, stop D K a = true) :
    (∑ x : Real D E, χ ((piecesOnly E).p x) * χ ((piecesOnly E).q x)) = 0 := by
  have hthree (c : H) : stop D K (N c) = false →
      stop D K (N (N c)) = false → stop D K (N (N (N c))) = true :=
    fun h _ => by simpa only [hstop, Bool.true_eq_false] using h
  rw [true_eq_outer_add_flat D E ho hp hq K hhit hdeg hkeep _
      (fun p q => mul_comm (χ p) (χ q)) hthree,
    outer_zero_of_corner_alternation D K hhit hdeg corner χ hχ hinc,
    no_flat_weight D K hhit hdeg _ hstop, zero_add]

include ho hp hq hkeep hdeg in
theorem true_sum_eq_flat_of_corner_incidence
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 0)
    (hinc : ∀ a : H, a.val.1 = none →
      corner (D.start a.val) ∨ corner (D.finish (intervalLast D K hhit a.val)))
    (d : H) (hd : stop D K d = false)
    (hu : ∀ a : H, stop D K a = false → a = d) (hne : N d ≠ d) :
    (∑ x : Real D E, χ ((piecesOnly E).p x) * χ ((piecesOnly E).q x)) =
      CellBoundaryChain.correction (fun p q => χ p * χ q)
        (D.start ((facePerm D K hhit hdeg).symm d).val)
        (D.start d.val) (D.start (N d).val) := by
  rw [true_eq_outer_add_flat D E ho hp hq K hhit hdeg hkeep _
      (fun p q => mul_comm (χ p) (χ q)) (one_flat_three D K hhit d hu hne),
    outer_zero_of_corner_incidence D K hhit corner χ hχ hinc, zero_add,
    one_flat_weight D K hhit hdeg _ d hd hu hne]

include ho hp hq hhit hkeep hdeg in
/-- Exterior incidence can be supplied on the old retained graph. -/
theorem true_sum_zero_of_old_corner_alternation
    (R : Plane → Prop) (hR : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
    (hsub : ∀ p, R p → K p)
    (hold : ∀ d : Occurrence n s, d.1 = none → K (D.start d) → R (D.start d))
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 1)
    (hinc : ∀ a : Retained D R, a.val.1 = none →
      let p := D.start a.val
      let q := D.finish (intervalLast D R hR a.val)
      (corner p ∧ ¬ corner q) ∨ (¬ corner p ∧ corner q))
    (hstop : ∀ a : H, stop D K a = true) :
    (∑ x : Real D E, χ ((piecesOnly E).p x) * χ ((piecesOnly E).q x)) = 0 := by
  apply true_sum_zero_of_corner_alternation D E ho hp hq K hhit hdeg hkeep corner χ hχ _ hstop
  intro a ha
  dsimp only
  rw [exterior_intervalLast_eq D K hhit R hR hsub hold a ha]
  exact hinc ⟨a.val, hold a.val ha a.property⟩ ha

include ho hp hq hkeep hdeg in
theorem true_sum_eq_flat_of_old_corner_incidence
    (R : Plane → Prop) (hR : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
    (hsub : ∀ p, R p → K p)
    (hold : ∀ d : Occurrence n s, d.1 = none → K (D.start d) → R (D.start d))
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 0)
    (hinc : ∀ a : Retained D R, a.val.1 = none →
      corner (D.start a.val) ∨ corner (D.finish (intervalLast D R hR a.val)))
    (d : H) (hd : stop D K d = false)
    (hu : ∀ a : H, stop D K a = false → a = d) (hne : N d ≠ d) :
    (∑ x : Real D E, χ ((piecesOnly E).p x) * χ ((piecesOnly E).q x)) =
      CellBoundaryChain.correction (fun p q => χ p * χ q)
        (D.start ((facePerm D K hhit hdeg).symm d).val)
        (D.start d.val) (D.start (N d).val) := by
  apply true_sum_eq_flat_of_corner_incidence D E ho hp hq K hhit hdeg hkeep corner χ hχ _ d hd hu hne
  intro a ha
  rw [exterior_intervalLast_eq D K hhit R hR hsub hold a ha]
  exact hinc ⟨a.val, hold a.val ha a.property⟩ ha

end ModTwo

end
end PolygonDissection.LeafBoundaryRawReadout

#print axioms PolygonDissection.LeafBoundaryRawReadout.true_eq_outer_add_flat
#print axioms PolygonDissection.LeafBoundaryRawReadout.one_flat_weight
#print axioms PolygonDissection.LeafBoundaryRawReadout.outer_zero_of_potential
#print axioms PolygonDissection.LeafBoundaryRawReadout.outer_zero_of_pointwise

#print axioms PolygonDissection.LeafBoundaryRawReadout.outer_zero_of_corner_alternation
#print axioms PolygonDissection.LeafBoundaryRawReadout.outer_zero_of_corner_incidence

#print axioms PolygonDissection.LeafBoundaryRawReadout.true_sum_zero_of_corner_alternation
#print axioms PolygonDissection.LeafBoundaryRawReadout.true_sum_eq_flat_of_corner_incidence

#print axioms PolygonDissection.LeafBoundaryRawReadout.exterior_intervalLast_eq

#print axioms PolygonDissection.LeafBoundaryRawReadout.true_sum_zero_of_old_corner_alternation
#print axioms PolygonDissection.LeafBoundaryRawReadout.true_sum_eq_flat_of_old_corner_incidence

#print axioms PolygonDissection.LeafBoundaryRawReadout.keep_of_augmented_exterior

#print axioms PolygonDissection.LeafBoundaryRawReadout.keep_of_augmented_nonstop
