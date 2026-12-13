import PolygonDissection.LeafActualPairing

/-! Projection of the actual endpoint-slot reach to the vertex graph.
A graph edge is one congruent true corner, not one true edge.
In particular no kernel number, J, boundary root or direction phase
is used for preservation of component membership. -/
namespace PolygonDissection.LeafVertexProjection
open Set ProblemStatement LeafRigidCorners LeafTrueEdges LeafActualCongruence
open LeafGeometricPairing LeafActualPairing LeafPairTransport LeafSlotPairing
noncomputable section

abbrev TaggedVertex := Bool × Plane

variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def slotVertex (d : (X ⊕ Y) × Bool) : TaggedVertex :=
  (placement d.1, if d.2 then q E F d.1 else p E F d.1)

/-- The VD graph retains the owner/true-corner witness in its edge
existential. Geometric vertex equality is tagged by placement. -/
def vertexAdj (Q : A → Set Plane) (f : A → RigidMotion)
    (u v : TaggedVertex) : Prop :=
  ∃ i a, trueCorner (Q i) a ∧
    ((u = (false,a) ∧ v = (true,(f i).toEquiv a)) ∨
     (v = (false,a) ∧ u = (true,(f i).toEquiv a)))

theorem vertexAdj_symm : Symmetric (vertexAdj Q f) := by
  rintro u v ⟨i,a,h,he⟩
  exact ⟨i,a,h,he.symm⟩

abbrev vertexReach (Q : A → Set Plane) (f : A → RigidMotion) :=
  Relation.ReflTransGen (vertexAdj Q f)

theorem congr_slot_forward (x : X) (b : Bool) :
    vertexAdj Q f (slotVertex E F (Sum.inl x,b))
      (slotVertex E F (lift (C E F f hf) (revC E F f hf) (Sum.inl x,b))) := by
  have h := congrEquiv_endpoints E F f hf x
  cases hr : congrReverse E F f hf x <;> simp [hr] at h
  · cases b
    · refine ⟨E.owner x,E.p x,(E.edge x).2.1,Or.inl ⟨rfl,?_⟩⟩
      simpa [slotVertex,lift,C,revC,across,acrossReverse,placement,p,q,starts,hr] using
        congrArg (fun a : Plane => (true,a)) h.1.symm
    · refine ⟨E.owner x,E.q x,(E.edge x).2.2.1,Or.inl ⟨rfl,?_⟩⟩
      simpa [slotVertex,lift,C,revC,across,acrossReverse,placement,p,q,starts,hr] using
        congrArg (fun a : Plane => (true,a)) h.2.symm
  · cases b
    · refine ⟨E.owner x,E.p x,(E.edge x).2.1,Or.inl ⟨rfl,?_⟩⟩
      simpa [slotVertex,lift,C,revC,across,acrossReverse,placement,p,q,starts,hr] using
        congrArg (fun a : Plane => (true,a)) h.1.symm
    · refine ⟨E.owner x,E.q x,(E.edge x).2.2.1,Or.inl ⟨rfl,?_⟩⟩
      simpa [slotVertex,lift,C,revC,across,acrossReverse,placement,p,q,starts,hr] using
        congrArg (fun a : Plane => (true,a)) h.2.symm

theorem congr_slot_adj (d : (X ⊕ Y) × Bool) :
    vertexAdj Q f (slotVertex E F d)
      (slotVertex E F (lift (C E F f hf) (revC E F f hf) d)) := by
  rcases d with ⟨a,b⟩
  cases a with
  | inl x => exact congr_slot_forward E F f hf x b
  | inr y =>
    let d : (X ⊕ Y) × Bool := (Sum.inr y,b)
    let L := lift (C E F f hf) (revC E F f hf)
    have hi : Function.Involutive L :=
      lift_involutive _ _ (across_involutive _) (across_reverse _ _)
    have h := congr_slot_forward E F f hf ((congrEquiv E F f hf).symm y)
      (Bool.xor b (congrReverse E F f hf ((congrEquiv E F f hf).symm y)))
    change vertexAdj Q f (slotVertex E F (L d)) (slotVertex E F (L (L d))) at h
    rw [hi d] at h
    exact vertexAdj_symm f h

theorem overlap_slot_vertex (d : (X ⊕ Y) × Bool) :
    slotVertex E F (lift (I E F) (exactReverse (I E F)) d) =
      slotVertex E F d := by
  classical
  rcases d with ⟨a,b⟩
  by_cases ha : I E F a = a
  · rw [(exactLift_fixed (I E F) (a,b)).mpr ha]
  · have h : ∃ c, opposite (p E F) (q E F) placement a c := by
      by_contra hn
      apply ha
      unfold I overlap
      rw [dif_neg hn]
    have he : opposite (p E F) (q E F) placement a (I E F a) := by
      unfold I overlap
      rw [dif_pos h]
      exact Classical.choose_spec h
    cases b <;> simp [slotVertex,lift,exactReverse,ha,← he.1,← he.2.1,← he.2.2]

theorem reach_to_vertex {d e : (X ⊕ Y) × Bool}
    (h : Reach (lift (C E F f hf) (revC E F f hf))
      (lift (I E F) (exactReverse (I E F))) d e) :
    vertexReach Q f (slotVertex E F d) (slotVertex E F e) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases hbc with he | he
    · rw [he]
      exact ih.tail (congr_slot_adj E F f hf b)
    · rw [he,overlap_slot_vertex]
      exact ih

def metricLength (a : X ⊕ Y) : ℝ := Real.sqrt (sqDist (p E F a) (q E F a))

theorem metricLength_pos (a : X ⊕ Y) : 0 < metricLength E F a := by
  have h : p E F a ≠ q E F a := by
    cases a with
    | inl x => exact (E.edge x).1
    | inr y => exact (F.edge y).1
  apply Real.sqrt_pos.2
  unfold sqDist
  by_contra hn
  have hx : (p E F a).1 = (q E F a).1 := by
    by_contra hne
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith [sq_nonneg ((p E F a).2-(q E F a).2)]
  have hy : (p E F a).2 = (q E F a).2 := by
    by_contra hne
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith [sq_nonneg ((p E F a).1-(q E F a).1)]
  exact h (Prod.ext hx hy)

include hf in
/-- All length, involution and endpoint-component constraints below
come from the same actual matching. Tree return and the identification
with the chosen compact source remain separate obligations. -/
theorem actual_leaf_data [Fintype X] [Fintype Y]
    (V W : Finset Plane)
    (hQ : ∀ i, IsClosed (Q i)) (hR : ∀ i, IsClosed (R i))
    (htQ : ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ Q i → z ∈ Q j → z ∈ Q k →
      k = i ∨ k = j)
    (htR : ∀ z ∉ W, ∀ i j k, i ≠ j → z ∈ R i → z ∈ R j → z ∈ R k →
      k = i ∨ k = j) :
    ∃ partner : Leaf (I E F) → Leaf (I E F),
    ∃ reverse : Leaf (I E F) → Bool,
      (∀ a, partner a ≠ a) ∧ Function.Involutive partner ∧
      (∀ a, reverse (partner a) = reverse a) ∧
      (∀ a, 0 < metricLength E F a.val ∧
        metricLength E F (partner a).val = metricLength E F a.val) ∧
      (∀ a b, vertexReach Q f (slotVertex E F (a.val,b))
        (slotVertex E F ((partner a).val,Bool.xor b (reverse a)))) := by
  obtain ⟨p',r,hfree,hi,hr,hl,hreach⟩ :=
    actual_leaf_pairing E F V W hQ hR htQ htR f hf
  refine ⟨p',r,hfree,hi,hr,?_,?_⟩
  · intro a
    exact ⟨metricLength_pos E F a.val,congrArg Real.sqrt (hl a)⟩
  · intro a b
    exact reach_to_vertex E F f hf (hreach a b)

end
end PolygonDissection.LeafVertexProjection

