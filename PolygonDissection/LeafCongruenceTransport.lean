import PolygonDissection.LeafCornerOccurrences

/-! Transport actual intrinsic edge occurrences, independently of how
either placement was subdivided. Ordered endpoints are an intermediate
representation: the final edge occurrence must identify endpoint swap
or use its actual interior-left orientation. -/
namespace PolygonDissection.LeafCongruenceTransport
open Set ProblemStatement LeafRigidCorners LeafTrueEdges
open LeafCornerOccurrences
noncomputable section

variable {A : Type*}

abbrev OrderedEdge (Q : A → Set Plane) :=
  {e : A × (Plane × Plane) // trueEdge (Q e.1) e.2.1 e.2.2}

def edgeMap (Q : A → Set Plane) (f : A → RigidMotion) (e : OrderedEdge Q) :
    OrderedEdge (fun i => (f i).toEquiv '' Q i) :=
  ⟨(e.val.1,((f e.val.1).toEquiv e.val.2.1,(f e.val.1).toEquiv e.val.2.2)),
    (trueEdge_image_iff (f e.val.1) (Q e.val.1) _ _).mpr e.property⟩

theorem edgeMap_bijective (Q : A → Set Plane) (f : A → RigidMotion) :
    Function.Bijective (edgeMap Q f) := by
  constructor
  · rintro ⟨⟨i,a,b⟩,he⟩ ⟨⟨j,c,d⟩,hf⟩ h
    have hv := congrArg Subtype.val h
    change (i,((f i).toEquiv a,(f i).toEquiv b)) =
      (j,((f j).toEquiv c,(f j).toEquiv d)) at hv
    have hij : i = j := congrArg Prod.fst hv
    subst j
    have ha := (f i).toEquiv.injective (congrArg (fun z : A × (Plane × Plane) => z.2.1) hv)
    have hb := (f i).toEquiv.injective (congrArg (fun z : A × (Plane × Plane) => z.2.2) hv)
    subst c
    subst d
    rfl
  · rintro ⟨⟨i,a,b⟩,he⟩
    let x := (f i).toEquiv.symm a
    let y := (f i).toEquiv.symm b
    have h : trueEdge (Q i) x y := by
      apply (trueEdge_image_iff (f i) (Q i) x y).mp
      simpa only [x,y,Equiv.apply_symm_apply] using he
    refine ⟨⟨(i,x,y),h⟩,?_⟩
    apply Subtype.ext
    change (i,((f i).toEquiv x,(f i).toEquiv y)) = (i,(a,b))
    simp [x,y]

theorem edgeMap_length (Q : A → Set Plane) (f : A → RigidMotion) (e : OrderedEdge Q) :
    sqDist (edgeMap Q f e).val.2.1 (edgeMap Q f e).val.2.2 =
      sqDist e.val.2.1 e.val.2.2 :=
  (f e.val.1).preserves _ _

def edgeSwap (Q : A → Set Plane) (e : OrderedEdge Q) : OrderedEdge Q := by
  refine ⟨(e.val.1,(e.val.2.2,e.val.2.1)),?_⟩
  obtain ⟨hne,ha,hb,hseg,hend⟩ := e.property
  refine ⟨hne.symm,hb,ha,?_,?_⟩
  · rw [segment_symm]
    exact hseg
  · intro x hx hc
    rw [segment_symm] at hx
    exact (hend x hx hc).symm

theorem edgeSwap_involutive (Q : A → Set Plane) :
    Function.Involutive (edgeSwap Q) := by
  intro e
  apply Subtype.ext
  rfl

theorem edgeSwap_free (Q : A → Set Plane) (e : OrderedEdge Q) :
    edgeSwap Q e ≠ e := by
  intro h
  exact e.property.1 (congrArg (fun d : OrderedEdge Q => d.val.2.1) h).symm

theorem edgeMap_swap (Q : A → Set Plane) (f : A → RigidMotion) (e : OrderedEdge Q) :
    edgeMap Q f (edgeSwap Q e) =
      edgeSwap (fun i => (f i).toEquiv '' Q i) (edgeMap Q f e) := by
  apply Subtype.ext
  rfl

end
end PolygonDissection.LeafCongruenceTransport
