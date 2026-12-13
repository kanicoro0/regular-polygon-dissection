import PolygonDissection.LeafAngleSupply
import PolygonDissection.TargetActualAngle

/-! Local demand on the actual owner-tagged true sectors. The same
raw angles used in the joint congruence theorem are used here.
This is a supplier for the existing LeafComponentBalance, not a
second VD graph or component definition. Unbuilt. -/
namespace PolygonDissection.LeafAngleDemand
open Set GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelCount
open CellAngularFiber CellAngleAccounting LeafAngleSupply LeafRigidCorners
open scoped BigOperators
noncomputable section
local notation "Plane" => AffineSectorTransport.Plane

variable {A : Type*} [Fintype A] {n : Option A → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : Option A → Set Plane}
variable (D : Data n v s Q) (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
variable (hs : ∀ i k l, k≠l → ∀ x∈ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
  (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧
  (x=v i l ∨ x=v i (ProblemStatement.next l)))
variable (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
  edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
variable (hvmem : ∀ i j, v i j∈V)

def trueSectors (p : Plane) [Fintype (Fiber D p)] : Finset (Fiber D p) := by
  classical
  exact Finset.univ.filter (fun d => d.val.1≠none ∧ trueCorner (Q d.val.1) p)

theorem mem_trueSectors (p : Plane) [Fintype (Fiber D p)] (d : Fiber D p) :
    d∈trueSectors D p ↔ d.val.1≠none ∧ trueCorner (Q d.val.1) p := by
  classical
  simp [trueSectors]

theorem angle_on_fiber (p : Plane) (d : Fiber D p) :
    rawAngle D d.val=sectorAngle D p d := by
  rcases d with ⟨d,hd⟩
  subst p
  rfl

include hn hv hb hs hex hvmem in
theorem omitted_real_flat (p : Plane) [Fintype (Fiber D p)]
    (d : Fiber D p) (hd : d∉trueSectors D p) (ho : d.val.1≠none) :
    sectorAngle D p d=Real.pi := by
  have h : ¬ trueCorner (Q d.val.1) (D.start d.val) := by
    rw [d.property]
    intro hh
    exact hd ((mem_trueSectors D p d).mpr ⟨ho,hh⟩)
  rw [← angle_on_fiber]
  exact (flat_iff D V hn hv hb hs hex hvmem d.val).mp h

include hn hv hb hs hex hvmem in
/-- Interior demand, including vertices whose true-sector set is
empty. The fiber is the actual raw one, with no artificial degree
or corner count assumption. -/
theorem interior_demand (p : Plane) [Fintype (Fiber D p)]
    (hreal : ∀ d : Fiber D p, d.val.1≠none)
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      12-6*(Fintype.card (Fiber D p) : ℝ) :=
  interior_budget (sectorAngle D p) (trueSectors D p)
    (fun d hd => omitted_real_flat D V hn hv hb hs hex hvmem p d hd (hreal d)) hsum

include hn hv hb hs hex hvmem in
/-- The unique exterior dart is excluded from the true-real sum.
Every other omitted sector is flat; the integer supply follows
from the checked accounting theorem without enumerating them. -/
theorem exterior_demand (p : Plane) [Fintype (Fiber D p)]
    (e : Fiber D p) (he : e.val.1=none) (k : ℤ)
    (hk : sectorAngle D p e=(k:ℝ)*(Real.pi/6))
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((18-6*(Fintype.card (Fiber D p) : ℤ)-k : ℤ):ℝ) := by
  apply exterior_grid_budget (sectorAngle D p) (trueSectors D p) e
    (fun hh => ((mem_trueSectors D p e).mp hh).1 he) k hk _ hsum
  intro d hd hne
  apply omitted_real_flat D V hn hv hb hs hex hvmem p d hd
  intro h
  apply hne
  apply Subtype.ext
  exact same_start_owner D d.val e.val (d.property.trans e.property.symm) (h.trans he.symm)


include hn hv hb hs hex hvmem in
/-- One common integer-demand formula at every actual raw vertex.
The boundary side correction vanishes; only genuine target corners
have a nonzero correction. The same marker as the finite profile is
used, rather than computing a second compact numbering. -/
theorem target_demand (p : Plane) [Fintype (Fiber D p)]
    (mark : Bool) (c : ℤ)
    (hmark : mark=true → onExterior D p)
    (hgrid : ∀ e : Fiber D p, e.val.1=none →
      sectorAngle D p e=((6+(if mark then c else 0) : ℤ):ℝ)*(Real.pi/6))
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((12-6*(degree D p : ℤ)-(if mark then c else 0) : ℤ):ℝ) := by
  classical
  have hcard : degree D p=Fintype.card (Fiber D p) := by
    rw [degree_eq_card,Nat.card_eq_fintype_card]
  by_cases h : onExterior D p
  · obtain ⟨d,hd,ho⟩ := h
    have he := exterior_demand D V hn hv hb hs hex hvmem p ⟨d,hd⟩ ho
      (6+(if mark then c else 0)) (hgrid ⟨d,hd⟩ ho) hsum
    rw [he,hcard]
    push_cast
    ring
  · have hm : mark=false := by
      cases mark
      · rfl
      · exact (h (hmark rfl)).elim
    have he := interior_demand D V hn hv hb hs hex hvmem p
      (fun d hd => h ⟨d.val,d.property,hd⟩) hsum
    rw [he,hcard,hm]
    push_cast
    simp

variable (hc : ∀ i, IsClosed (Q i))
variable (hreg : ∀ i, closure (interior (Q i))=Q i)
variable (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))

include hn hv hb hs hex hvmem hc hreg hdis in
theorem square_demand (p : Plane) (hp : p∈V)
    [Fintype (Fiber D p)] [Nonempty (Fiber D p)]
    (mark : Bool) (hmark : mark=true ↔ TargetSideSupport.SquareCorner p)
    (hfront : frontier (Q none)=frontier (ProblemStatement.square 1))
    (hdisX : Disjoint (ProblemStatement.square 1) (interior (Q none)))
    (hclosed : IsClosed (ProblemStatement.square 1))
    (hconv : Convex ℝ (ProblemStatement.square 1)) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((12-6*(degree D p : ℤ)-(if mark then 3 else 0) : ℤ):ℝ) := by
  apply target_demand D V hn hv hb hs hex hvmem p mark 3
  · intro hm
    have h := hmark.mp hm
    apply (exterior_iff_frontier D V hb hex hvmem p hp).mpr
    rw [hfront]
    exact TargetCornerGeometry.square_corner_frontier (by norm_num) p h.1 h.2
  · intro e he
    have h := TargetActualAngle.raw_square_angle D V hb hex hfront hdisX
      hclosed hconv p e he
    cases hm : mark
    · have hn' : ¬ TargetSideSupport.SquareCorner p := by
        intro hh
        have hh' := hmark.mpr hh
        simp [hm] at hh'
      simpa [hm,hn'] using h
    · have hh := hmark.mp hm
      simpa [hm,hh] using h
  · exact full_local_sum D V hn hv hb hs hex hvmem hc hreg hdis p

include hn hv hb hs hex hvmem hc hreg hdis in
theorem triangle_demand (p : Plane) (hp : p∈V)
    [Fintype (Fiber D p)] [Nonempty (Fiber D p)]
    (a : ℝ) (ha : 0<a)
    (mark : Bool) (hmark : mark=true ↔ ∃ i : Fin 3, p=TargetCornerOwnership.corner a i)
    (hfront : frontier (Q none)=frontier (ProblemStatement.triangle a))
    (hdisX : Disjoint (ProblemStatement.triangle a) (interior (Q none))) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((12-6*(degree D p : ℤ)-(if mark then 4 else 0) : ℤ):ℝ) := by
  apply target_demand D V hn hv hb hs hex hvmem p mark 4
  · intro hm
    obtain ⟨i,hi⟩ := hmark.mp hm
    apply (exterior_iff_frontier D V hb hex hvmem p hp).mpr
    rw [hfront,hi]
    exact TargetCornerGeometry.triangle_corner_frontier ha i
  · intro e he
    have h := TargetActualAngle.raw_triangle_angle D V a ha hb hex hfront hdisX p e he
    cases hm : mark
    · have hn' : ¬ ∃ i : Fin 3, p=TargetCornerOwnership.corner a i := by
        intro hh
        have hh' := hmark.mpr hh
        simp [hm] at hh'
      simpa [hm,hn'] using h
    · have hh := hmark.mp hm
      simpa [hm,hh] using h
  · exact full_local_sum D V hn hv hb hs hex hvmem hc hreg hdis p


include hn hv hb hs hex hvmem in
/-- A vanishing centered demand cannot have exactly one true sector.
This removes a second geometric flatness/count case split at
ordinary vertices: the unique nonzero weight could not sum to zero. -/
theorem zero_demand_not_singleton (p : Plane) [Fintype (Fiber D p)]
    (hz : (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0) :
    (trueSectors D p).card≠1 := by
  classical
  intro hone
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hone
  have hm : d∈trueSectors D p := by rw [hd]; simp
  have htrue := ((mem_trueSectors D p d).mp hm).2
  rw [hd,Finset.sum_singleton] at hz
  unfold shifted at hz
  have ha : sectorAngle D p d/(Real.pi/6)=6 := by linarith
  have hpi := (div_eq_iff (show Real.pi/6≠0 by positivity)).mp ha
  have hflat : sectorAngle D p d=Real.pi := by linarith
  have hraw : trueCorner (Q d.val.1) (D.start d.val) := by
    rw [d.property]
    exact htrue
  exact ((true_iff D V hn hv hb hs hex hvmem d.val).mp hraw)
    ((angle_on_fiber D p d).trans hflat)

include hn hv hb hs hex hvmem in
/-- At an unmarked degree-two vertex with zero demand, the number
of actual true real sectors is zero or two. In particular, every
such vertex actually present in the VD graph has degree two. -/
theorem ordinary_true_degree (p : Plane) [Fintype (Fiber D p)]
    (hdegree : degree D p=2)
    (hz : (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0) :
    (trueSectors D p).card=0 ∨ (trueSectors D p).card=2 := by
  have hcard : Fintype.card (Fiber D p)=2 := by
    rw [degree_eq_card,Nat.card_eq_fintype_card] at hdegree
    exact hdegree
  have hle := Finset.card_le_univ (trueSectors D p)
  have hne := zero_demand_not_singleton D V hn hv hb hs hex hvmem p hz
  omega

include hn hv hb hs hex hvmem in
/-- If that ordinary vertex is on the exterior, its exterior dart
does not count as a true real sector. Thus the true-sector set is
empty, so no VD endpoint is lost in suppressing it. -/
theorem ordinary_side_empty (p : Plane) [Fintype (Fiber D p)]
    (e : Fiber D p) (he : e.val.1=none) (hdegree : degree D p=2)
    (hz : (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0) :
    (trueSectors D p).card=0 := by
  classical
  have hcard : Fintype.card (Fiber D p)=2 := by
    rw [degree_eq_card,Nat.card_eq_fintype_card] at hdegree
    exact hdegree
  have hs' : trueSectors D p ⊆ Finset.univ.erase e := by
    intro d hd
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro hh
    subst d
    exact ((mem_trueSectors D p e).mp hd).1 he
  have hle := Finset.card_le_card hs'
  rw [Finset.card_erase_of_mem (Finset.mem_univ e),Finset.card_univ,hcard] at hle
  rcases ordinary_true_degree D V hn hv hb hs hex hvmem p hdegree hz with h|h
  · exact h
  · omega


/-- If two distinct sectors are at least pi, the entire raw fiber
contains exactly those two, both flat. This is the only angular
inequality needed to count retained sectors at branches. -/
theorem two_large_sectors {H : Type*} [Fintype H] (a : H → ℝ)
    (hpos : ∀ d, 0<a d) (hsum : ∑ d, a d=2*Real.pi)
    (e d : H) (hne : d≠e) (he : Real.pi≤a e) (hd : Real.pi≤a d) :
    Fintype.card H=2 ∧ a e=Real.pi ∧ a d=Real.pi := by
  classical
  let T := (Finset.univ : Finset H).erase e
  let R := T.erase d
  have hT : d∈T := by simp [T,hne]
  have h1 := Finset.sum_erase_add (s := (Finset.univ : Finset H)) a (Finset.mem_univ e)
  have h2 := Finset.sum_erase_add (s := T) a hT
  change (∑ x∈T, a x)+a e=∑ x : H, a x at h1
  change (∑ x∈R, a x)+a d=∑ x∈T, a x at h2
  have hn : 0≤∑ x∈R, a x := Finset.sum_nonneg (fun x _ => (hpos x).le)
  have hz : (∑ x∈R, a x)=0 := by linarith
  have hR : R=∅ := by
    by_contra h
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hx' := Finset.single_le_sum (f := a) (fun y _ => (hpos y).le) hx
    linarith [hpos x]
  have hTc : T.card=1 := by
    have h := Finset.card_erase_of_mem hT
    change R.card=T.card-1 at h
    rw [hR,Finset.card_empty] at h
    have hp : 0<T.card := Finset.card_pos.mpr ⟨d,hT⟩
    omega
  have hcard := Finset.card_erase_of_mem (Finset.mem_univ e)
  change T.card=Fintype.card H-1 at hcard
  refine ⟨by omega,by linarith,by linarith⟩

include hn hv hb hs hex hvmem in
/-- The existing positive-angle exclusion gives the pointwise
true stop at every retained exterior occurrence, not merely its
degree. No enumeration of the surrounding fiber is needed. -/
theorem retained_exterior_true (p : Plane) [Fintype (Fiber D p)]
    (e d : Fiber D p) (he : e.val.1=none) (hd : d.val.1≠none)
    (hpos : ∀ x : Fiber D p, 0<sectorAngle D p x)
    (hsum : ∑ x : Fiber D p, sectorAngle D p x=2*Real.pi)
    (hlarge : Real.pi≤sectorAngle D p e)
    (hret : Real.pi<sectorAngle D p e ∨ 3≤degree D p) :
    trueCorner (Q d.val.1) p := by
  classical
  by_contra hf
  have hraw : ¬ trueCorner (Q d.val.1) (D.start d.val) := by
    rw [d.property]
    exact hf
  have hangle : sectorAngle D p d=Real.pi :=
    (angle_on_fiber D p d).symm.trans
      ((flat_iff D V hn hv hb hs hex hvmem d.val).mp hraw)
  have hne : d≠e := by
    intro h
    exact hd (h ▸ he)
  have h := two_large_sectors (sectorAngle D p) hpos hsum e d hne hlarge hangle.ge
  rcases hret with hret|hret
  · exact (ne_of_gt hret) h.2.1
  · rw [degree_eq_card,Nat.card_eq_fintype_card,h.1] at hret
    omega

/-- At an interior triple there cannot be two distinct flat
sectors. The corresponding real-flat raw occurrence is unique
via flat_iff; no angle integrality or global rotation is used. -/
theorem flat_sector_unique (p : Plane) [Fintype (Fiber D p)]
    (hdegree : degree D p=3)
    (hpos : ∀ x : Fiber D p, 0<sectorAngle D p x)
    (hsum : ∑ x : Fiber D p, sectorAngle D p x=2*Real.pi)
    (e d : Fiber D p)
    (he : sectorAngle D p e=Real.pi)
    (hd : sectorAngle D p d=Real.pi) : d=e := by
  classical
  by_contra hn
  have h := two_large_sectors (sectorAngle D p) hpos hsum e d hn he.ge hd.ge
  rw [degree_eq_card,Nat.card_eq_fintype_card,h.1] at hdegree
  omega


include hn hv hb hs hex hvmem in
/-- At every retained exterior vertex all real sectors are true.
The alternatives are a strict target corner or at least one port.
The formula uses the existing raw degree, not another kernel. -/
theorem retained_exterior_degree (p : Plane) [Fintype (Fiber D p)]
    (e : Fiber D p) (he : e.val.1=none)
    (hpos : ∀ d : Fiber D p, 0<sectorAngle D p d)
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi)
    (hlarge : Real.pi≤sectorAngle D p e)
    (hret : Real.pi<sectorAngle D p e ∨ 3≤degree D p) :
    (trueSectors D p).card=degree D p-1 := by
  classical
  have hcard : degree D p=Fintype.card (Fiber D p) := by
    rw [degree_eq_card,Nat.card_eq_fintype_card]
  have hset : trueSectors D p=(Finset.univ : Finset (Fiber D p)).erase e := by
    ext d
    rw [mem_trueSectors,Finset.mem_erase]
    simp only [Finset.mem_univ,and_true]
    constructor
    · intro h hde
      subst d
      exact h.1 he
    · intro hd
      have ho : d.val.1≠none := by
        intro h
        apply hd
        apply Subtype.ext
        exact same_start_owner D d.val e.val (d.property.trans e.property.symm) (h.trans he.symm)
      exact ⟨ho,retained_exterior_true D V hn hv hb hs hex hvmem p e d he ho
        hpos hsum hlarge hret⟩
  rw [hset,Finset.card_erase_of_mem (Finset.mem_univ e),Finset.card_univ,← hcard]

include hn hv hb hs hex hvmem in
/-- At an interior triple the flat type needs only an existential
flat-sector mark. At most one sector is flat (indeed at most one
is >= pi). Convex/reflex both have three true corners. -/
theorem interior_triple_degree (p : Plane) [Fintype (Fiber D p)]
    (hreal : ∀ d : Fiber D p, d.val.1≠none)
    (hdegree : degree D p=3)
    (hpos : ∀ d : Fiber D p, 0<sectorAngle D p d)
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi)
    (flat : Bool) (hflat : flat=true ↔ ∃ d : Fiber D p, sectorAngle D p d=Real.pi) :
    (trueSectors D p).card=if flat then 2 else 3 := by
  classical
  have hcard : Fintype.card (Fiber D p)=3 := by
    rw [degree_eq_card,Nat.card_eq_fintype_card] at hdegree
    exact hdegree
  have hmem (d : Fiber D p) :
      d∈trueSectors D p ↔ sectorAngle D p d≠Real.pi := by
    rw [mem_trueSectors,← angle_on_fiber]
    have ht := true_iff D V hn hv hb hs hex hvmem d.val
    rw [d.property] at ht
    rw [ht]
    exact and_iff_right (hreal d)
  cases hf : flat
  · have hnone (d : Fiber D p) : sectorAngle D p d≠Real.pi := by
      intro he
      have h := hflat.mpr ⟨d,he⟩
      simp [hf] at h
    have hs' : trueSectors D p=Finset.univ := by
      ext d
      simp [hmem,hnone]
    simp [hf,hs',hcard]
  · obtain ⟨e,he⟩ := hflat.mp hf
    have hs' : trueSectors D p=(Finset.univ : Finset (Fiber D p)).erase e := by
      ext d
      rw [hmem,Finset.mem_erase]
      simp only [Finset.mem_univ,and_true]
      constructor
      · intro hd h
        exact hd (h ▸ he)
      · intro hd h
        exact hd (flat_sector_unique D p hdegree hpos hsum e d he h)
    simp only [Bool.true_eq, if_true, hs', Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, hcard]


/-! Pointwise consequences of the existing degree and demand
suppliers. These are consumed by the real retained boundary chain,
not a new local angle calculation. Unbuilt. -/

/-- A single local budget determines whether the old vertex is
neutral. With a genuine target marker c>0, a raw degree >=2
and mark=0 are the only way to have zero demand. -/
theorem demand_zero_iff_ordinary (p : Plane)
    [Fintype (Fiber D p)] (mark : Bool) (c : ℤ) (hc : 0<c)
    (hdegree : 2≤degree D p)
    (hb : (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((12-6*(degree D p : ℤ)-(if mark then c else 0) : ℤ):ℝ)) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0 ↔
      degree D p=2 ∧ mark=false := by
  rw [hb]
  constructor
  · intro h
    have hz : (12-6*(degree D p : ℤ)-(if mark then c else 0) : ℤ)=0 := by
      exact_mod_cast h
    cases hm : mark
    · simp [hm] at hz
      exact ⟨by omega,rfl⟩
    · simp [hm] at hz
      omega
  · rintro ⟨hd,hm⟩
    norm_num [hd,hm]

theorem true_sector_exists_of_demand_ne_zero (p : Plane)
    [Fintype (Fiber D p)]
    (h : (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) ≠ 0) :
    ∃ d : Fiber D p, d.val.1≠none ∧ trueCorner (Q d.val.1) p := by
  classical
  by_contra hn
  have he : trueSectors D p=∅ := by
    by_contra hne
    obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact hn ⟨d,(mem_trueSectors D p d).mp hd⟩
  apply h
  rw [he]
  simp

include hn hv hb hs hex hvmem in
/-- An ordinary exterior degree-two point cannot be added by a
real true corner. In particular K=R there for the existing
CellBoundaryChain.augmented, once the zero demand is supplied. -/
theorem ordinary_side_no_true (p : Plane) [Fintype (Fiber D p)]
    (e d : Fiber D p) (he : e.val.1=none) (hd : d.val.1≠none)
    (hdegree : degree D p=2)
    (hz : (∑ x∈trueSectors D p, shifted (sectorAngle D p x))=0) :
    ¬ trueCorner (Q d.val.1) p := by
  classical
  intro ht
  have hm := (mem_trueSectors D p d).mpr ⟨hd,ht⟩
  have hcard := ordinary_side_empty D V hn hv hb hs hex hvmem p e he hdegree hz
  have hpos := Finset.card_pos.mpr ⟨d,hm⟩
  omega

include hn hv hb hs hex hvmem in
/-- At a degree-two point having at least one true real sector,
every outgoing dart is a true real sector. This includes the
ordinary bends added to K and excludes all flat occurrences there. -/
theorem ordinary_true_all (p : Plane) [Fintype (Fiber D p)]
    (hdegree : degree D p=2)
    (hz : (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0)
    (e : Fiber D p) (he : e.val.1≠none)
    (ht : trueCorner (Q e.val.1) p) (d : Fiber D p) :
    d.val.1≠none ∧ trueCorner (Q d.val.1) p := by
  classical
  have hm := (mem_trueSectors D p e).mpr ⟨he,ht⟩
  have hpos := Finset.card_pos.mpr ⟨e,hm⟩
  have hcase := ordinary_true_degree D V hn hv hb hs hex hvmem p hdegree hz
  have htwo : (trueSectors D p).card=2 := by omega
  have hc : Fintype.card (Fiber D p)=2 := by
    rw [degree_eq_card,Nat.card_eq_fintype_card] at hdegree
    exact hdegree
  have hall : trueSectors D p=(Finset.univ : Finset (Fiber D p)) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hc,htwo]
  apply (mem_trueSectors D p d).mp
  rw [hall]
  exact Finset.mem_univ _



/-- Positivity on the actual fiber follows from the checked ray
injectivity and the checked nonfixed local rotation. -/
theorem sector_pos (p : Plane)
    (hinj : Function.Injective (angleKey D p)) (d : Fiber D p) :
    0<sectorAngle D p d := by
  exact DirectedAngle.turn_pos_of_different_rays
    (fun he => ccw_ne D p d (hinj he.symm))

/-- The old point test is exactly the nonzero demand test at a
raw vertex when the marker denotes an actual target corner. -/
theorem keep_iff_nonzero (corners : Finset Plane) (p : Plane)
    [Fintype (Fiber D p)] (d : Fiber D p) (c : ℤ) (hc : 0 < c)
    (h : (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) =
      ((12 - 6 * (degree D p : ℤ) - (if p ∈ corners then c else 0) : ℤ) : ℝ)) :
    CellKernelMarking.keep D corners p ↔
      (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) ≠ 0 := by
  have hdeg := degree_ge_two D p d.val d.property
  have hz := demand_zero_iff_ordinary D p (decide (p ∈ corners)) c hc hdeg (by simpa using h)
  by_cases hp : p ∈ corners
  · simp only [CellKernelMarking.keep, hp, true_or, true_iff]
    intro he
    have hm := (hz.mp he).2
    simp [hp] at hm
  · have he : (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) = 0 ↔
        degree D p = 2 := by simpa [hp] using hz
    simp only [CellKernelMarking.keep, hp, false_or, ne_eq, he]
    omega

include hn hv hb hs hex hvmem in
/-- At an exterior point any real true sector forces old retention.
Thus augmenting by true corners adds no exterior stops. -/
theorem keep_of_exterior_true (corners : Finset Plane) (p : Plane)
    [Fintype (Fiber D p)] (e d : Fiber D p)
    (he : e.val.1 = none) (hd : d.val.1 ≠ none) (ht : trueCorner (Q d.val.1) p)
    (c : ℤ) (hc : 0 < c)
    (h : (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) =
      ((12 - 6 * (degree D p : ℤ) - (if p ∈ corners then c else 0) : ℤ) : ℝ)) :
    CellKernelMarking.keep D corners p := by
  by_contra hn'
  have hdeg : degree D p = 2 := by
    rw [← e.property]
    exact CellKernelMarking.keep_degree_two D corners e.val (by rwa [e.property])
  have hz : (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) = 0 :=
    not_ne_iff.mp (fun hne => hn' ((keep_iff_nonzero D corners p e c hc h).mpr hne))
  exact ordinary_side_no_true D V hn hv hb hs hex hvmem p e d he hd hdeg hz ht

end
end PolygonDissection.LeafAngleDemand

#print axioms PolygonDissection.LeafAngleDemand.interior_triple_degree
#print axioms PolygonDissection.LeafAngleDemand.retained_exterior_degree
#print axioms PolygonDissection.LeafAngleDemand.ordinary_side_no_true
#print axioms PolygonDissection.LeafAngleDemand.ordinary_true_all

#print axioms PolygonDissection.LeafAngleDemand.keep_iff_nonzero
#print axioms PolygonDissection.LeafAngleDemand.keep_of_exterior_true
