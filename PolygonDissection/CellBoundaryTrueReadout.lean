import PolygonDissection.CellBoundaryChain
import PolygonDissection.CellKernelFaces
import PolygonDissection.LeafLocalStops
import PolygonDissection.LeafTrueRunSegments

/-! Actual retained face -> intrinsic true successor, for the existing
shortFinish correction (zero, one, or two consecutive flat stops).
This is a narrow unbuilt adapter, not another boundary-chain theorem.
Stage into PolygonDissection only after the cited imports are available. -/
namespace PolygonDissection.CellBoundaryTrueReadout
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelIntervals CellKernelFaces LeafSynchronizedStops
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → AffineSectorTransport.Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set AffineSectorTransport.Plane}
variable (D : Data n v s Q) (K : AffineSectorTransport.Plane → Prop)
variable (hhit : ∀ i, ∃ b : FaceCell (s i), K (D.start ⟨i,b⟩))
variable (hdeg : ∀ d, ¬ K (D.start d) → degree D (D.start d)=2)
variable (hkeep : ∀ d : Occurrence n s, d.1 ≠ none →
  trueCorner (Q d.1) (D.start d) → K (D.start d))

local notation "H" => Retained D K
local notation "L" => intervalLast D K hhit
local notation "N" => CellKernelFaces.next D K hhit

def facePerm : Equiv.Perm H :=
  Equiv.ofBijective N (next_bijective D K hhit hdeg)

theorem perm_apply (a : H) : facePerm D K hhit hdeg a = N a := rfl

theorem next_raw (a : H) : (N a).val = D.phi (L a.val) :=
  kernel_successor D K hhit a

theorem next_point (a : H) : D.start (N a).val = D.finish (L a.val) := by
  rw [next_raw D K hhit,D.phi_endpoint]

def stop (a : H) : Bool := by
  classical
  exact decide (a.val.1=none ∨ trueCorner (Q a.val.1) (D.start a.val))

theorem stop_real (a : H) (hr : a.val.1≠none) :
    stop D K a=true ↔ trueCorner (Q a.val.1) (D.start a.val) := by
  classical
  simp [stop,hr]

include hkeep in
theorem first_run (a : H) (hr : a.val.1≠none) :
    Run D (trueCorner (Q a.val.1)) a.val (L a.val)
      (intervalSteps D K hhit a.val) := by
  apply retained_true_run D K hhit a
  intro d ho ht
  exact hkeep d (by rwa [ho]) ht

include hkeep in
/-- Extend through a flat retained stop using the already defined
true-run relation. No direction/metric fact is used here. -/
theorem extend_run (a b : H) (hr : a.val.1≠none)
    (ho : b.val.1=a.val.1)
    {l : Occurrence n s} {k : ℕ}
    (h : Run D (trueCorner (Q a.val.1)) a.val l k)
    (hn : D.phi l=b.val)
    (hf : ¬ trueCorner (Q a.val.1) (D.start b.val)) :
    ∃ m, Run D (trueCorner (Q a.val.1)) a.val (L b.val) m := by
  have hb := first_run D K hhit hkeep b (by rwa [ho])
  rw [ho] at hb
  have hflat : ¬ trueCorner (Q a.val.1) (D.finish l) := by
    rw [← D.phi_endpoint l,hn]
    exact hf
  have h' := run_snoc D _ h hflat
  rw [hn] at h'
  exact ⟨_,run_concat D _ h' hb⟩

include hkeep hdeg in
/-- A passing owner's two K intervals have three different endpoints,
without recovering the old three-port star. The nonreturn premise is
supplied by the positive multiplier in LeafTrueRunSegments.trueRun_chord
and D.nondegenerate, even when either endpoint itself is flat.
Only the two selected arms are involved. -/
theorem flat_neighbors_distinct
    (hnever : ∀ (a l : Occurrence n s) (k : ℕ),
      Run D (trueCorner (Q a.1)) a l k → D.start a ≠ D.finish l)
    (f : H) (hr : f.val.1≠none)
    (hf : ¬ trueCorner (Q f.val.1) (D.start f.val)) :
    let p := (facePerm D K hhit hdeg).symm f
    let b := N f
    D.start p.val ≠ D.start f.val ∧
    D.start f.val ≠ D.start b.val ∧
    D.start p.val ≠ D.start b.val := by
  let p := (facePerm D K hhit hdeg).symm f
  let b := N f
  have hn : N p=f := (facePerm D K hhit hdeg).apply_symm_apply f
  have ho : f.val.1=p.val.1 := by
    have h := next_owner D K hhit p
    rwa [hn] at h
  have hpr : p.val.1≠none := fun h => hr (ho.trans h)
  have hp := first_run D K hhit hkeep p hpr
  have hq := first_run D K hhit hkeep f hr
  have hpf : D.start f.val=D.finish (L p.val) := by
    rw [← hn,next_point D K hhit]
  have hfb : D.start b.val=D.finish (L f.val) := next_point D K hhit f
  have hraw : D.phi (L p.val)=f.val :=
    (next_raw D K hhit p).symm.trans (congrArg Subtype.val hn)
  have hflat : ¬ trueCorner (Q p.val.1) (D.start f.val) := by
    rwa [← ho]
  obtain ⟨k,hk⟩ := extend_run D K hhit hkeep p f hpr ho hp hraw hflat
  refine ⟨?_,?_,?_⟩
  · rw [hpf]
    exact hnever _ _ _ hp
  · rw [hfb]
    exact hnever _ _ _ hq
  · rw [hfb]
    exact hnever _ _ _ hk

include hdeg in
/-- The two neighbors of an interior retained dart have internal
ports. For the flat correction this rules out the zero-port old
corners without recovering all three arms of the old star. -/
theorem interior_neighbors_have_ports (d : H)
    (hi : ¬ onExterior D (D.start d.val)) :
    0 < ports D (D.start ((facePerm D K hhit hdeg).symm d).val) ∧
      0 < ports D (D.start (N d).val) := by
  classical
  let a := (facePerm D K hhit hdeg).symm d
  have hnext : N a = d := (facePerm D K hhit hdeg).apply_symm_apply d
  have hraw := (next_raw D K hhit a).symm.trans (congrArg Subtype.val hnext)
  have hd : d.val.1 ≠ none := fun h => hi ⟨d.val, rfl, h⟩
  have hL : (L a.val).1 ≠ none := by
    have h : (D.phi (L a.val)).1 = d.val.1 :=
      congrArg (fun x : Occurrence n s => x.1) hraw
    change (L a.val).1 = d.val.1 at h
    rwa [h]
  have htL : (D.twin (L a.val)).1 ≠ none := by
    intro h
    apply hi
    refine ⟨D.twin (L a.val), ?_, h⟩
    rw [CellEdgeGraph.twin_start, ← D.phi_endpoint, hraw]
  have hports (p : AffineSectorTransport.Plane) (e : Occurrence n s)
      (hp : D.start e = p) (he : e.1 ≠ none) (hte : (D.twin e).1 ≠ none) :
      0 < ports D p := by
    unfold ports
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨e, @Finset.mem_univ _ (Fintype.ofFinite _) e, ?_⟩
    rw [if_pos ⟨hp, he, hte⟩]
    decide
  have ha := CellKernelConnectivity.block_owners D K hdeg
    (interval_spec D K hhit a.val).1
  refine ⟨hports _ a.val rfl (ha.1.symm ▸ hL) (ha.2.symm ▸ htL), ?_⟩
  have ht : (D.twin d.val).1 ≠ none := by
    intro h
    exact hi ⟨D.rho d.val, D.rho_start d.val, h⟩
  have hb := CellKernelConnectivity.block_owners D K hdeg
    (interval_spec D K hhit d.val).1
  apply hports _ (D.twin (L d.val))
  · rw [CellEdgeGraph.twin_start, next_point D K hhit]
  · exact hb.2 ▸ ht
  · rw [D.twin_involutive]
    exact hb.1 ▸ hd

section ActualTwoArms

open Set GeometricSubdivision
local notation "Plane" => AffineSectorTransport.Plane
variable (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l →
    ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)

include hn hv hb hs hex hvmem hkeep hdeg in
theorem actual_flat_neighbors_distinct (f : H) (hr : f.val.1 ≠ none)
    (hf : ¬ trueCorner (Q f.val.1) (D.start f.val)) :
    let p := (facePerm D K hhit hdeg).symm f
    let b := N f
    D.start p.val ≠ D.start f.val ∧
    D.start f.val ≠ D.start b.val ∧
    D.start p.val ≠ D.start b.val :=
  flat_neighbors_distinct D K hhit hdeg hkeep
    (fun _ _ _ h => LeafTrueRunSegments.trueRun_nonreturn D V hn hv hb hs hex hvmem h)
    f hr hf

end ActualTwoArms

/-- First true stop identifies the actual intrinsic true successor. -/
theorem read_run (a b : H) (ha : trueCorner (Q a.val.1) (D.start a.val))
    (ho : (N b).val.1=a.val.1)
    {k : ℕ} (h : Run D (trueCorner (Q a.val.1)) a.val (L b.val) k)
    (ht : trueCorner (Q (N b).val.1) (D.start (N b).val)) :
    D.start (nextTrue D (⟨a.val,ha⟩ : Corner D)).val =
      D.start (N b).val := by
  rw [ho,next_point D K hhit] at ht
  have he := (trueRun_unique D (⟨a.val,ha⟩ : Corner D) _ _ h ht).1
  rw [nextTrue_point,← he,next_point D K hhit]

include hkeep hdeg in
/-- The geometric first-return identity needed by the EXISTING
shortFinish telescope; works with two consecutive flat stops as well
as the one-flat Pair33 pilot. -/
theorem read_shortFinish (a : H) (hr : a.val.1≠none)
    (ha : trueCorner (Q a.val.1) (D.start a.val))
    (hthree : ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true) :
    D.start (nextTrue D (⟨a.val,ha⟩ : Corner D)).val =
      CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
        (fun c : H => D.start c.val) (stop D K) a := by
  let b := N a
  let c := N b
  let d := N c
  have hb : b.val.1=a.val.1 := next_owner D K hhit a
  have hc : c.val.1=a.val.1 := (next_owner D K hhit b).trans hb
  have hd : d.val.1=a.val.1 := (next_owner D K hhit c).trans hc
  have hbr : b.val.1≠none := by rwa [hb]
  have hcr : c.val.1≠none := by rwa [hc]
  have hdr : d.val.1≠none := by rwa [hd]
  have hrun := first_run D K hhit hkeep a hr
  cases hs : stop D K b with
  | true =>
    have ht := (stop_real D K b hbr).mp hs
    have he := read_run D K hhit a a ha hb hrun ht
    simpa only [CellBoundaryChain.shortFinish,perm_apply,show N a=b from rfl,
      hs,if_true] using he
  | false =>
    have hf : ¬ trueCorner (Q a.val.1) (D.start b.val) := by
      rw [← hb]
      intro ht
      have hh := (stop_real D K b hbr).mpr ht
      rw [hs] at hh
      contradiction
    obtain ⟨k,hk⟩ := extend_run D K hhit hkeep a b hr hb hrun
      (next_raw D K hhit a).symm hf
    cases hs' : stop D K c with
    | true =>
      have ht := (stop_real D K c hcr).mp hs'
      have he := read_run D K hhit a b ha hc hk ht
      simpa only [CellBoundaryChain.shortFinish,perm_apply,show N a=b from rfl,
        show N b=c from rfl,hs,hs',Bool.false_eq_true,if_false,if_true] using he
    | false =>
      have hf' : ¬ trueCorner (Q a.val.1) (D.start c.val) := by
        rw [← hc]
        intro ht
        have hh := (stop_real D K c hcr).mpr ht
        rw [hs'] at hh
        contradiction
      obtain ⟨k',hk'⟩ := extend_run D K hhit hkeep a c hr hc hk
        (next_raw D K hhit b).symm hf'
      have hs'' : stop D K d=true := hthree a hs hs'
      have ht := (stop_real D K d hdr).mp hs''
      have he := read_run D K hhit a c ha hd hk' ht
      simpa only [CellBoundaryChain.shortFinish,perm_apply,show N a=b from rfl,
        show N b=c from rfl,hs,hs',Bool.false_eq_true,if_false] using he

abbrev RealTrue := {c : Corner D // c.val.1≠none}
abbrev KeptTrue := {a : H // a.val.1≠none ∧
  trueCorner (Q a.val.1) (D.start a.val)}

/-- Same raw occurrence, hence no selected-leaf enumeration. -/
def trueStartEquiv : RealTrue D ≃ KeptTrue D K where
  toFun c := ⟨⟨c.val.val,hkeep c.val.val c.property c.val.property⟩,
    c.property,c.val.property⟩
  invFun a := ⟨⟨a.val.val,a.property.2⟩,a.property.1⟩
  left_inv c := Subtype.ext (Subtype.ext rfl)
  right_inv a := Subtype.ext (Subtype.ext rfl)

variable {M : Type*} [AddCommMonoid M]
variable (W : AffineSectorTransport.Plane → AffineSectorTransport.Plane → M)

include hkeep hdeg in
theorem true_sum [Fintype (RealTrue D)] [Fintype (KeptTrue D K)]
    (hthree : ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true) :
    (∑ c : RealTrue D, W (D.start c.val.val) (D.start (nextTrue D c.val).val)) =
    ∑ a : KeptTrue D K, W (D.start a.val.val)
      (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
        (fun c : H => D.start c.val) (stop D K) a.val) := by
  apply Fintype.sum_equiv (trueStartEquiv D K hkeep)
  intro c
  let a := (trueStartEquiv D K hkeep) c
  change W (D.start a.val.val) (D.start (nextTrue D (⟨a.val.val,a.property.2⟩ :
    Corner D)).val) = W (D.start a.val.val)
      (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
        (fun c : H => D.start c.val) (stop D K) a.val)
  rw [read_shortFinish D K hhit hdeg hkeep a.val a.property.1 a.property.2 hthree]

end
end PolygonDissection.CellBoundaryTrueReadout

#print axioms PolygonDissection.CellBoundaryTrueReadout.flat_neighbors_distinct
#print axioms PolygonDissection.CellBoundaryTrueReadout.read_shortFinish

#print axioms PolygonDissection.CellBoundaryTrueReadout.actual_flat_neighbors_distinct

#print axioms PolygonDissection.CellBoundaryTrueReadout.interior_neighbors_have_ports
