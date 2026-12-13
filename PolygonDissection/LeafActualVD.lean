import PolygonDissection.LeafVertexProjection

/-! The VD edge is the owner-tagged T corner; the S corner is
normalized by the actual inverse rigid motion. Distinct corners at
one point remain distinct parallel edge occurrences. The finite
graph is the range of these labels, not an enumeration of paths. -/
namespace PolygonDissection.LeafActualVD
open Set ProblemStatement LeafRigidCorners LeafTrueEdges LeafActualCongruence
open LeafGeometricPairing LeafActualPairing LeafPairTransport LeafSlotPairing
open LeafVertexProjection
noncomputable section

variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

abbrev Slot (X Y : Type*) := (X ⊕ Y) × Bool

def label : Slot X Y → A × Plane
  | (Sum.inl x,b) => (E.owner x,if b then E.q x else E.p x)
  | (Sum.inr y,b) => (F.owner y,
      (f (F.owner y)).toEquiv.symm (if b then F.q y else F.p y))

def endVertex (e : A × Plane) (b : Bool) : TaggedVertex :=
  if b then (true,(f e.1).toEquiv e.2) else (false,e.2)

theorem slotVertex_label (d : Slot X Y) :
    slotVertex E F d = endVertex f (label E F f d) (placement d.1) := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [slotVertex,endVertex,label,placement,p,q,starts]

include hf in
theorem label_corner (d : Slot X Y) :
    trueCorner (Q (label E F f d).1) (label E F f d).2 := by
  rcases d with ⟨a,b⟩
  cases a with
  | inl x =>
    cases b
    · exact (E.edge x).2.1
    · exact (E.edge x).2.2.1
  | inr y =>
    cases b
    · change trueCorner (Q (F.owner y)) ((f (F.owner y)).toEquiv.symm (F.p y))
      apply (trueCorner_image_iff (f (F.owner y)) _ _).mp
      rw [hf,Equiv.apply_symm_apply]
      exact (F.edge y).2.1
    · change trueCorner (Q (F.owner y)) ((f (F.owner y)).toEquiv.symm (F.q y))
      apply (trueCorner_image_iff (f (F.owner y)) _ _).mp
      rw [hf,Equiv.apply_symm_apply]
      exact (F.edge y).2.2.1

abbrev Cs := lift (C E F f hf) (revC E F f hf)
abbrev Is := lift (I E F) (exactReverse (I E F))

theorem Cs_involutive : Function.Involutive (Cs E F f hf) :=
  lift_involutive _ _ (across_involutive _) (across_reverse _ _)

theorem Cs_placement (d : Slot X Y) :
    placement (Cs E F f hf d).1 = !placement d.1 := by
  rcases d with ⟨a,b⟩
  cases a <;> rfl

theorem Cs_label_forward (x : X) (b : Bool) :
    label E F f (Cs E F f hf (Sum.inl x,b)) =
      label E F f (Sum.inl x,b) := by
  let y := congrEquiv E F f hf x
  have ho : F.owner y = E.owner x := (matchFun_spec E F f hf x).1
  have he := congrEquiv_endpoints E F f hf x
  cases hr : congrReverse E F f hf x <;> simp [hr] at he
  · cases b
    · simp only [Cs,lift,C,revC,across,acrossReverse,hr,label]
      change (F.owner y,(f (F.owner y)).toEquiv.symm (F.p y)) =
        (E.owner x,E.p x)
      rw [ho,← he.1,Equiv.symm_apply_apply]
    · simp only [Cs,lift,C,revC,across,acrossReverse,hr,label]
      change (F.owner y,(f (F.owner y)).toEquiv.symm (F.q y)) =
        (E.owner x,E.q x)
      rw [ho,← he.2,Equiv.symm_apply_apply]
  · cases b
    · simp only [Cs,lift,C,revC,across,acrossReverse,hr,label]
      change (F.owner y,(f (F.owner y)).toEquiv.symm (F.q y)) =
        (E.owner x,E.p x)
      rw [ho,← he.1,Equiv.symm_apply_apply]
    · simp only [Cs,lift,C,revC,across,acrossReverse,hr,label]
      change (F.owner y,(f (F.owner y)).toEquiv.symm (F.p y)) =
        (E.owner x,E.q x)
      rw [ho,← he.2,Equiv.symm_apply_apply]

theorem Cs_label (d : Slot X Y) :
    label E F f (Cs E F f hf d) = label E F f d := by
  rcases d with ⟨a,b⟩
  cases a with
  | inl x => exact Cs_label_forward E F f hf x b
  | inr y =>
    let d : Slot X Y := (Sum.inr y,b)
    have h := Cs_label_forward E F f hf ((congrEquiv E F f hf).symm y)
      (Bool.xor b (congrReverse E F f hf ((congrEquiv E F f hf).symm y)))
    change label E F f (Cs E F f hf (Cs E F f hf d)) =
      label E F f (Cs E F f hf d) at h
    rw [Cs_involutive E F f hf d] at h
    exact h.symm

/-- Nonfixed I moves at the same vertex to a different owner.
This is strictly stronger than preservation of the vertex component;
it ensures a different VD edge even for parallel edges. -/
theorem Is_label_ne (d : Slot X Y) (hn : Is E F d ≠ d) :
    label E F f (Is E F d) ≠ label E F f d := by
  classical
  rcases d with ⟨a,b⟩
  have ha : I E F a ≠ a := fun h => hn ((exactLift_fixed (I E F) (a,b)).mpr h)
  have hex : ∃ c, opposite (p E F) (q E F) placement a c := by
    by_contra h
    apply ha
    unfold I overlap
    rw [dif_neg h]
  have he : opposite (p E F) (q E F) placement a (I E F a) := by
    unfold I overlap
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  intro h
  have hown := congrArg Prod.fst h
  cases a with
  | inl x =>
    cases hI : I E F (Sum.inl x) with
    | inl y =>
      have he' : E.p x = E.q y ∧ E.q x = E.p y := by
        simpa [opposite,hI,placement,p,q,starts] using he
      have ho : E.owner y = E.owner x := by
        simpa [Is,lift,hI,label] using hown
      exact opposite_other_owner E he' ho.symm
    | inr y => simp [opposite,hI,placement] at he
  | inr x =>
    cases hI : I E F (Sum.inr x) with
    | inl y => simp [opposite,hI,placement] at he
    | inr y =>
      have he' : F.p x = F.q y ∧ F.q x = F.p y := by
        simpa [opposite,hI,placement,p,q,starts] using he
      have ho : F.owner y = F.owner x := by
        simpa [Is,lift,hI,label] using hown
      exact opposite_other_owner F he' ho.symm

abbrev V := Set.range (slotVertex E F)
abbrev Edge := Set.range (label E F f)

def vertex (d : Slot X Y) : V E F := ⟨_,d,rfl⟩
def edge (d : Slot X Y) : Edge E F f := ⟨_,d,rfl⟩

instance [Finite X] [Finite Y] : Finite (V E F) :=
  Finite.of_surjective (vertex E F) (by rintro ⟨x,d,rfl⟩; exact ⟨d,rfl⟩)
instance [Finite X] [Finite Y] : Finite (Edge E F f) :=
  Finite.of_surjective (edge E F f) (by rintro ⟨x,d,rfl⟩; exact ⟨d,rfl⟩)

include hf in
theorem endVertex_mem (e : Edge E F f) (b : Bool) :
    endVertex f e.val b ∈ Set.range (slotVertex E F) := by
  obtain ⟨d,hd⟩ := e.property
  by_cases h : placement d.1 = b
  · exact ⟨d,by rw [slotVertex_label,hd,h]⟩
  · refine ⟨Cs E F f hf d,?_⟩
    rw [slotVertex_label,Cs_label,hd,Cs_placement]
    have hb : (! (placement d.1)) = b := by
      cases b <;> cases hp : placement d.1 <;> simp_all
    rw [hb]

def src (e : Edge E F f) : V E F :=
  ⟨_,endVertex_mem E F f hf e false⟩
def dst (e : Edge E F f) : V E F :=
  ⟨_,endVertex_mem E F f hf e true⟩

theorem C_ends (d : Slot X Y) :
    (vertex E F d = src E F f hf (edge E F f d) ∧
      vertex E F (Cs E F f hf d) = dst E F f hf (edge E F f d)) ∨
    (vertex E F d = dst E F f hf (edge E F f d) ∧
      vertex E F (Cs E F f hf d) = src E F f hf (edge E F f d)) := by
  have h := slotVertex_label E F f d
  have hc := slotVertex_label E F f (Cs E F f hf d)
  rw [Cs_label,Cs_placement] at hc
  cases hp : placement d.1
  · exact Or.inl ⟨Subtype.ext (by simpa [hp] using h),
      Subtype.ext (by simpa [hp] using hc)⟩
  · exact Or.inr ⟨Subtype.ext (by simpa [hp] using h),
      Subtype.ext (by simpa [hp] using hc)⟩

theorem I_vertex (d : Slot X Y) :
    vertex E F (Is E F d) = vertex E F d :=
  Subtype.ext (overlap_slot_vertex E F d)

theorem I_edge_ne (d : Slot X Y) (h : Is E F d ≠ d) :
    edge E F f (Is E F d) ≠ edge E F f d :=
  fun he => Is_label_ne E F f d h (congrArg Subtype.val he)

end
end PolygonDissection.LeafActualVD
