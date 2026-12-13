import PolygonDissection.LeafGeometricPairing
import PolygonDissection.LeafTrueEdgeCoverage

/-! The unordered edge enumeration is a *derived* interface on
the raw witness. Its target-side uniqueness is precisely what
permits congruence to be lifted without a new choice of geometry. -/
namespace PolygonDissection.LeafActualCongruence
open Set ProblemStatement LeafRigidCorners LeafTrueEdges
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells LeafRawBridge LeafCornerOccurrences LeafTrueRuns
open LeafTruePermutation LeafTrueRunSegments LeafTrueEdgeCoverage
noncomputable section

def sameEnds {P : Type*} (a b c d : P) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem sameEnds_symm {P : Type*} {a b c d : P}
    (h : sameEnds a b c d) : sameEnds c d a b := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact Or.inl ⟨h.symm,h'.symm⟩
  · exact Or.inr ⟨h'.symm,h.symm⟩

theorem sameEnds_trans {P : Type*} {a b c d x y : P}
    (h : sameEnds a b c d) (g : sameEnds c d x y) :
    sameEnds a b x y := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
    rcases g with ⟨g,g'⟩ | ⟨g,g'⟩
  · exact Or.inl ⟨h.trans g,h'.trans g'⟩
  · exact Or.inr ⟨h.trans g,h'.trans g'⟩
  · exact Or.inr ⟨h.trans g',h'.trans g⟩
  · exact Or.inl ⟨h.trans g',h'.trans g⟩

structure EdgeSystem {A : Type*} (Q : A → Set Plane) (X : Type*) where
  owner : X → A
  p : X → Plane
  q : X → Plane
  edge : ∀ x, trueEdge (Q (owner x)) (p x) (q x)
  covers : ∀ i a b, trueEdge (Q i) a b →
    ∃ x, owner x = i ∧ sameEnds (p x) (q x) a b
  unique : ∀ x y, owner x = owner y →
    sameEnds (p x) (q x) (p y) (q y) → x = y

section Raw
variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
variable (D : Data n v s Q) (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
  (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
  (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)

include hn hv hb hs hex hvmem in
def rawEdges : EdgeSystem Q (Corner D) where
  owner x := x.val.1
  p x := D.start x.val
  q x := D.start (nextTrue D x).val
  edge := nextTrue_edge D V hn hv hb hs hex hvmem
  covers := by
    intro i a b he
    obtain ⟨d,⟨hd,ha⟩,_⟩ := corner_occurrence D V hn hv hb hs hex hvmem i a he.2.1
    have hc : trueCorner (Q d.1) (D.start d) := by rw [hd,ha]; exact he.2.1
    let x : Corner D := ⟨d,hc⟩
    have he' : trueEdge (Q x.val.1) (D.start x.val) b := by
      change trueEdge (Q d.1) (D.start d) b
      rw [hd,ha]
      exact he
    have hx := trueEdge_from_corner D V hn hv hb hs hex hvmem x b he'
    rcases hx with hx | hx
    · exact ⟨x,hd,Or.inl ⟨ha,hx.symm⟩⟩
    · let y := (truePerm D).symm x
      have hnext : nextTrue D y = x := (truePerm D).apply_symm_apply x
      have ho : y.val.1 = i := (nextTrue_owner D y).symm.trans
        ((congrArg (fun z : Corner D => z.val.1) hnext).trans hd)
      exact ⟨y,ho,Or.inr ⟨hx.symm,by rw [hnext]; exact ha⟩⟩
  unique := by
    intro x y ho h
    rcases h with h | h
    · apply Subtype.ext
      exact raw_owner_start_injective D x.val y.val ho h.1
    · have hxy : nextTrue D x = y := by
        apply Subtype.ext
        exact raw_owner_start_injective D _ _ ((nextTrue_owner D x).trans ho) h.2
      have hyx : nextTrue D y = x := by
        apply Subtype.ext
        exact raw_owner_start_injective D _ _ ((nextTrue_owner D y).trans ho.symm) h.1.symm
      exact False.elim (nextTrue_no_two_cycle D V hn hv hb hs hex hvmem x
        (by rw [hxy,hyx]))

end Raw

section Congruence
variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def congrMatch (x : X) (y : Y) : Prop :=
  F.owner y = E.owner x ∧
  sameEnds ((f (E.owner x)).toEquiv (E.p x))
    ((f (E.owner x)).toEquiv (E.q x)) (F.p y) (F.q y)

include hf in
theorem match_exists (x : X) : ∃ y, congrMatch E F f x y := by
  have he := (trueEdge_image_iff (f (E.owner x)) (Q (E.owner x)) _ _).mpr (E.edge x)
  rw [hf] at he
  obtain ⟨y,ho,hy⟩ := F.covers _ _ _ he
  exact ⟨y,ho,sameEnds_symm hy⟩

theorem match_right_unique {x : X} {y z : Y}
    (hy : congrMatch E F f x y) (hz : congrMatch E F f x z) : y = z :=
  F.unique y z (hy.1.trans hz.1.symm) (sameEnds_trans (sameEnds_symm hy.2) hz.2)

theorem match_left_unique {x z : X} {y : Y}
    (hx : congrMatch E F f x y) (hz : congrMatch E F f z y) : x = z := by
  have ho : E.owner x = E.owner z := hx.1.symm.trans hz.1
  have he := sameEnds_trans hx.2 (sameEnds_symm hz.2)
  rw [← ho] at he
  apply E.unique x z ho
  rcases he with h | h
  · exact Or.inl ⟨(f (E.owner x)).toEquiv.injective h.1,
      (f (E.owner x)).toEquiv.injective h.2⟩
  · exact Or.inr ⟨(f (E.owner x)).toEquiv.injective h.1,
      (f (E.owner x)).toEquiv.injective h.2⟩

include hf in
theorem match_surj (y : Y) : ∃ x, congrMatch E F f x y := by
  let i := F.owner y
  let a := (f i).toEquiv.symm (F.p y)
  let b := (f i).toEquiv.symm (F.q y)
  have he : trueEdge (Q i) a b := by
    apply (trueEdge_image_iff (f i) (Q i) a b).mp
    rw [hf]
    simpa only [a,b,Equiv.apply_symm_apply] using F.edge y
  obtain ⟨x,ho,hx⟩ := E.covers i a b he
  refine ⟨x,ho.symm,?_⟩
  change sameEnds ((f (E.owner x)).toEquiv (E.p x))
    ((f (E.owner x)).toEquiv (E.q x)) (F.p y) (F.q y)
  rw [ho]
  rcases hx with h | h
  · exact Or.inl ⟨by rw [h.1]; exact (f i).toEquiv.apply_symm_apply _,
      by rw [h.2]; exact (f i).toEquiv.apply_symm_apply _⟩
  · exact Or.inr ⟨by rw [h.1]; exact (f i).toEquiv.apply_symm_apply _,
      by rw [h.2]; exact (f i).toEquiv.apply_symm_apply _⟩

def matchFun (x : X) : Y := Classical.choose (match_exists E F f hf x)

theorem matchFun_spec (x : X) :
    congrMatch E F f x (matchFun E F f hf x) :=
  Classical.choose_spec (match_exists E F f hf x)

def congrEquiv : X ≃ Y := Equiv.ofBijective (matchFun E F f hf) (by
  constructor
  · intro x z h
    have hz := matchFun_spec E F f hf z
    rw [← h] at hz
    exact match_left_unique E F f (matchFun_spec E F f hf x) hz
  · intro y
    obtain ⟨x,hx⟩ := match_surj E F f hf y
    exact ⟨x,match_right_unique E F f (matchFun_spec E F f hf x) hx⟩)

def congrReverse (x : X) : Bool := by
  classical
  exact decide ((f (E.owner x)).toEquiv (E.p x) = F.q (congrEquiv E F f hf x))

theorem congrEquiv_length (x : X) :
    sqDist (F.p (congrEquiv E F f hf x)) (F.q (congrEquiv E F f hf x)) =
      sqDist (E.p x) (E.q x) := by
  have h := (matchFun_spec E F f hf x).2
  change sameEnds ((f (E.owner x)).toEquiv (E.p x))
    ((f (E.owner x)).toEquiv (E.q x)) (F.p (congrEquiv E F f hf x))
    (F.q (congrEquiv E F f hf x)) at h
  rcases h with h | h
  · rw [← h.1,← h.2]
    exact (f (E.owner x)).preserves _ _
  · rw [← h.2,← h.1]
    rw [(f (E.owner x)).preserves]
    unfold sqDist
    ring

theorem congrEquiv_endpoints (x : X) :
    if congrReverse E F f hf x then
      (f (E.owner x)).toEquiv (E.p x) = F.q (congrEquiv E F f hf x) ∧
      (f (E.owner x)).toEquiv (E.q x) = F.p (congrEquiv E F f hf x)
    else
      (f (E.owner x)).toEquiv (E.p x) = F.p (congrEquiv E F f hf x) ∧
      (f (E.owner x)).toEquiv (E.q x) = F.q (congrEquiv E F f hf x) := by
  classical
  have h := (matchFun_spec E F f hf x).2
  change sameEnds ((f (E.owner x)).toEquiv (E.p x))
    ((f (E.owner x)).toEquiv (E.q x)) (F.p (congrEquiv E F f hf x))
    (F.q (congrEquiv E F f hf x)) at h
  unfold congrReverse
  rcases h with h | h
  · have hn : (f (E.owner x)).toEquiv (E.p x) ≠ F.q (congrEquiv E F f hf x) := by
      rw [h.1]
      exact (F.edge _).1
    rw [show decide ((f (E.owner x)).toEquiv (E.p x) = F.q (congrEquiv E F f hf x)) = false from decide_eq_false hn]
    exact h
  · simp [h.1,h.2]

end Congruence
end
end PolygonDissection.LeafActualCongruence
