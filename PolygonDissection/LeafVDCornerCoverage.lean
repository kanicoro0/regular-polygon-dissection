import PolygonDissection.LeafActualVD
import PolygonDissection.LeafRealPieces

/-! The finite VD edge labels are exactly intrinsic true corners
in one placement, not the two endpoint slots incident to each corner.
This prevents double counting in degree and angle sums. -/
namespace PolygonDissection.LeafVDCornerCoverage
open Set ProblemStatement LeafRigidCorners LeafTrueEdges LeafActualCongruence
open LeafCornerOccurrences LeafRealPieces LeafActualVD
noncomputable section

variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def edgeCorner (e : Edge E F f) : IntrinsicCorner Q := by
  refine ⟨e.val,?_⟩
  obtain ⟨d,hd⟩ := e.property
  rw [← hd]
  exact label_corner E F f hf d

theorem edgeCorner_bijective
    (hstart : ∀ i p, trueCorner (Q i) p → ∃ x, E.owner x = i ∧ E.p x = p) :
    Function.Bijective (edgeCorner E F f hf) := by
  constructor
  · intro a b h
    exact Subtype.ext (congrArg (fun c : IntrinsicCorner Q => c.val) h)
  · rintro ⟨⟨i,p⟩,hp⟩
    obtain ⟨x,hi,hp'⟩ := hstart i p hp
    refine ⟨edge E F f (Sum.inl x,false),?_⟩
    exact Subtype.ext (Prod.ext hi hp')

def cornerEquiv
    (hstart : ∀ i p, trueCorner (Q i) p → ∃ x, E.owner x = i ∧ E.p x = p) :
    Edge E F f ≃ IntrinsicCorner Q :=
  Equiv.ofBijective (edgeCorner E F f hf) (edgeCorner_bijective E F f hf hstart)

theorem restricted_starts {B : Type*} {P : B → Set Plane} {Z : Type*}
    (G : EdgeSystem P Z) (ι : A → B) (hi : Function.Injective ι)
    (hstart : ∀ i p, trueCorner (P i) p → ∃ x, G.owner x = i ∧ G.p x = p)
    (i : A) (p : Plane) (hp : trueCorner (P (ι i)) p) :
    ∃ x, (restrictEdges G ι hi).owner x = i ∧ (restrictEdges G ι hi).p x = p := by
  obtain ⟨x,hx,hp'⟩ := hstart (ι i) p hp
  let z : RealEdges G ι := ⟨x,⟨i,hx⟩⟩
  refine ⟨z,?_,hp'⟩
  apply hi
  exact (realOwner_spec G ι z).symm.trans hx

section Raw
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder DirectedCells
variable {B : Type*} [Fintype B] {n : B → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {P : B → Set Plane}
variable (D : Data n v s P) (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (P i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
  (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
  (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)

theorem raw_starts (i : B) (p : Plane) (hp : trueCorner (P i) p) :
    ∃ x, (rawEdges D V hn hv hb hs hex hvmem).owner x = i ∧
      (rawEdges D V hn hv hb hs hex hvmem).p x = p := by
  obtain ⟨d,⟨hi,hd⟩,_⟩ := corner_occurrence D V hn hv hb hs hex hvmem i p hp
  have hc : trueCorner (P d.1) (D.start d) := by rw [hi,hd]; exact hp
  exact ⟨⟨d,hc⟩,hi,hd⟩

end Raw
end
end PolygonDissection.LeafVDCornerCoverage
