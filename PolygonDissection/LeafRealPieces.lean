import PolygonDissection.LeafActualCongruence

/-! Restrict the derived true-edge enumeration to the actual pieces.
The exterior face in the common subdivision is never assumed congruent
between triangle and square. Restriction does not change endpoint data
or produce a new subdivision. -/
namespace PolygonDissection.LeafRealPieces
open Set ProblemStatement LeafActualCongruence
noncomputable section

variable {A B X : Type*} {Q : B → Set Plane}
variable (E : EdgeSystem Q X) (ι : A → B)

abbrev RealEdges := {x : X // ∃ i : A, E.owner x = ι i}

def realOwner (x : RealEdges E ι) : A := Classical.choose x.property

theorem realOwner_spec (x : RealEdges E ι) :
    E.owner x.val = ι (realOwner E ι x) :=
  Classical.choose_spec x.property

def restrictEdges (hi : Function.Injective ι) :
    EdgeSystem (fun i => Q (ι i)) (RealEdges E ι) where
  owner := realOwner E ι
  p x := E.p x.val
  q x := E.q x.val
  edge := by
    intro x
    rw [← realOwner_spec E ι x]
    exact E.edge x.val
  covers := by
    intro i a b h
    obtain ⟨x,hx,he⟩ := E.covers (ι i) a b h
    let z : RealEdges E ι := ⟨x,⟨i,hx⟩⟩
    refine ⟨z,?_,he⟩
    apply hi
    exact (realOwner_spec E ι z).symm.trans hx
  unique := by
    intro x y ho he
    apply Subtype.ext
    apply E.unique x.val y.val ?_ he
    rw [realOwner_spec E ι x,realOwner_spec E ι y,ho]

/-- In particular the exterior owner none is not in the domain of C. -/
theorem some_injective (A : Type*) :
    Function.Injective (Option.some : A → Option A) := by
  intro a b h
  exact Option.some.inj h

def piecesOnly {A X : Type*} {Q : Option A → Set Plane}
    (E : EdgeSystem Q X) :
    EdgeSystem (fun i : A => Q (some i)) (RealEdges E Option.some) :=
  restrictEdges E Option.some (some_injective A)

end
end PolygonDissection.LeafRealPieces
