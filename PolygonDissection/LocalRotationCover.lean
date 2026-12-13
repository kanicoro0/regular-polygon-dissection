import PolygonDissection.CellFaceOrder

open Set
namespace PolygonDissection.LocalRotationCover
open LocalPolygonGeometry CellOwnerWitness CellFaceOrder GeometricSubdivision
open AffineSectorTransport
noncomputable section

/-- A small punctured coordinate box is preconnected. Use four overlapping
convex rectangles, not an angle parameter, radial retraction or rank theorem. -/
def smallBox (p : Plane) (r : ℝ) : Set Plane :=
  Ioo (p.1-r) (p.1+r) ×ˢ Ioo (p.2-r) (p.2+r)

theorem punctured_box (p : Plane) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (smallBox p r \ {p}) := by
  let A : Set Plane := Ioo (p.1-r) (p.1+r) ×ˢ Ioo p.2 (p.2+r)
  let B : Set Plane := Ioo (p.1-r) p.1 ×ˢ Ioo (p.2-r) (p.2+r)
  let C : Set Plane := Ioo (p.1-r) (p.1+r) ×ˢ Ioo (p.2-r) p.2
  let E : Set Plane := Ioo p.1 (p.1+r) ×ˢ Ioo (p.2-r) (p.2+r)
  have hA : IsPreconnected A :=
    ((convex_Ioo (𝕜 := ℝ) _ _).prod (convex_Ioo _ _)).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_Ioo (𝕜 := ℝ) _ _).prod (convex_Ioo _ _)).isPreconnected
  have hC : IsPreconnected C :=
    ((convex_Ioo (𝕜 := ℝ) _ _).prod (convex_Ioo _ _)).isPreconnected
  have hE : IsPreconnected E :=
    ((convex_Ioo (𝕜 := ℝ) _ _).prod (convex_Ioo _ _)).isPreconnected
  let x : Plane := (p.1-r/2,p.2+r/2)
  let y : Plane := (p.1-r/2,p.2-r/2)
  let z : Plane := (p.1+r/2,p.2-r/2)
  have hxA : x ∈ A := by
    change (p.1-r/2 ∈ Ioo (p.1-r) (p.1+r)) ∧
      (p.2+r/2 ∈ Ioo p.2 (p.2+r))
    constructor <;> constructor <;> linarith
  have hxB : x ∈ B := by
    change (p.1-r/2 ∈ Ioo (p.1-r) p.1) ∧
      (p.2+r/2 ∈ Ioo (p.2-r) (p.2+r))
    constructor <;> constructor <;> linarith
  have hyB : y ∈ B := by
    change (p.1-r/2 ∈ Ioo (p.1-r) p.1) ∧
      (p.2-r/2 ∈ Ioo (p.2-r) (p.2+r))
    constructor <;> constructor <;> linarith
  have hyC : y ∈ C := by
    change (p.1-r/2 ∈ Ioo (p.1-r) (p.1+r)) ∧
      (p.2-r/2 ∈ Ioo (p.2-r) p.2)
    constructor <;> constructor <;> linarith
  have hzC : z ∈ C := by
    change (p.1+r/2 ∈ Ioo (p.1-r) (p.1+r)) ∧
      (p.2-r/2 ∈ Ioo (p.2-r) p.2)
    constructor <;> constructor <;> linarith
  have hzE : z ∈ E := by
    change (p.1+r/2 ∈ Ioo p.1 (p.1+r)) ∧
      (p.2-r/2 ∈ Ioo (p.2-r) (p.2+r))
    constructor <;> constructor <;> linarith
  have hconn : IsPreconnected (((A ∪ B) ∪ C) ∪ E) :=
    IsPreconnected.union z (Or.inr hzC) hzE
      (IsPreconnected.union y (Or.inr hyB) hyC
        (IsPreconnected.union x hxA hxB hA hB) hC) hE
  convert hconn using 1
  ext w
  constructor
  · rintro ⟨hw,hn⟩
    have hn' : w ≠ p := hn
    by_cases hleft : w.1 < p.1
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hw.1.1,hleft⟩,hw.2⟩))
    by_cases hright : p.1 < w.1
    · exact Or.inr ⟨⟨hright,hw.1.2⟩,hw.2⟩
    have hx : w.1 = p.1 := le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)
    have hy : w.2 ≠ p.2 := fun h => hn' (Prod.ext hx h)
    rcases lt_or_gt_of_ne hy with h | h
    · exact Or.inl (Or.inr ⟨hw.1,hw.2.1,h⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hw.1,h,hw.2.2⟩))
  · rintro (((h | h) | h) | h)
    · exact ⟨⟨h.1,⟨by linarith [h.2.1],h.2.2⟩⟩,
        fun he => (ne_of_gt h.2.1) (congrArg Prod.snd he)⟩
    · exact ⟨⟨⟨h.1.1,by linarith [h.1.2]⟩,h.2⟩,
        fun he => (ne_of_lt h.1.2) (congrArg Prod.fst he)⟩
    · exact ⟨⟨h.1,⟨h.2.1,by linarith [h.2.2]⟩⟩,
        fun he => (ne_of_lt h.2.2) (congrArg Prod.snd he)⟩
    · exact ⟨⟨⟨by linarith [h.1.1],h.1.2⟩,h.2⟩,
        fun he => (ne_of_gt h.1.1) (congrArg Prod.fst he)⟩

/-- A finite closed cover near a vertex: if each overlap away from the
vertex links its two incident owner occurrences by one rotation step
(in either direction), every forward-invariant predicate on that fiber
is constant. This does not use a degree bound or a cyclic angular order. -/
theorem local_label_constant {X I H : Type*} [TopologicalSpace X] [Finite I]
    (Q : I → Set X) (S : Set X) (owner : H → I) (r : H → H)
    (hc : ∀ i, IsClosed (Q i)) (hS : IsPreconnected S)
    (hcover : S ⊆ ⋃ i, Q i)
    (howner : Function.Injective owner)
    (htouch : ∀ a : H, (S ∩ Q (owner a)).Nonempty)
    (hocc : ∀ i, (S ∩ Q i).Nonempty → ∃ a : H, owner a = i)
    (hoverlap : ∀ a b : H, a ≠ b → (S ∩ (Q (owner a) ∩ Q (owner b))).Nonempty →
      r a = b ∨ r b = a)
    (P : H → Prop) (hstep : ∀ a, P (r a) ↔ P a) :
    ∀ a b : H, P a ↔ P b := by
  classical
  let c : I → Prop := fun i => ∃ a : H, owner a = i ∧ P a
  have hlabel (a : H) : c (owner a) ↔ P a := by
    constructor
    · rintro ⟨b,hb,hP⟩
      exact howner hb ▸ hP
    · intro h
      exact ⟨a,rfl,h⟩
  have hcompat (i j : I) (x : X) (hx : x ∈ S) (hi : x ∈ Q i) (hj : x ∈ Q j) :
      c i = c j := by
    obtain ⟨a,ha⟩ := hocc i ⟨x,hx,hi⟩
    obtain ⟨b,hb⟩ := hocc j ⟨x,hx,hj⟩
    rw [← ha,← hb]
    apply propext
    apply (hlabel a).trans
    apply Iff.trans _ (hlabel b).symm
    by_cases he : a = b
    · rw [he]
    · have hx' : (S ∩ (Q (owner a) ∩ Q (owner b))).Nonempty :=
        ⟨x,hx,ha.symm ▸ hi,hb.symm ▸ hj⟩
      rcases hoverlap a b he hx' with h | h
      · rw [← h]
        exact (hstep a).symm
      · rw [← h]
        exact hstep b
  intro a b
  have h := FiniteClosedCover.label_constant S Q c hS hc hcover hcompat (htouch a) (htouch b)
  exact (hlabel a).symm.trans ((Iff.of_eq h).trans (hlabel b))


/-- A closed finite family can be localized with each index retained.
The existing existential localization theorem does not retain a
specified index of a point's membership. -/
theorem localize_membership {X I : Type*} [TopologicalSpace X] [Finite I]
    (K : I → Set X) (hc : ∀ i, IsClosed (K i)) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ i x, x ∈ U → x ∈ K i → p ∈ K i := by
  classical
  let B : Set X := ⋃ i : {i : I // p ∉ K i}, K i.val
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun i => hc i.val)
  refine ⟨Bᶜ,hB.isOpen_compl,?_,?_⟩
  · intro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact i.property hi
  · intro i x hx hxi
    by_contra hn
    exact hx (mem_iUnion.mpr ⟨⟨i,hn⟩,hxi⟩)

/-- On a finite domain, an injective forward step preserves membership
in any forward-closed predicate in both directions. No cycle enumeration. -/
theorem forward_iff {H : Type*} [Finite H] (r : H → H)
    (hinj : Function.Injective r) (P : H → Prop)
    (hstep : ∀ a, P a → P (r a)) (a : H) : P (r a) ↔ P a := by
  let f : {a : H // P a} → {a : H // P a} := fun a => ⟨r a.val,hstep a.val a.property⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  have hs := Finite.surjective_of_injective hf
  refine ⟨?_,hstep a⟩
  intro ha
  obtain ⟨b,hb⟩ := hs ⟨r a,ha⟩
  have he : r b.val = r a := congrArg Subtype.val hb
  exact hinj he ▸ b.property

theorem local_rotation_reaches {X I H : Type*} [TopologicalSpace X]
    [Finite I] [Finite H] (Q : I → Set X) (S : Set X)
    (owner : H → I) (r : H → H) (hinj : Function.Injective r)
    (hc : ∀ i, IsClosed (Q i)) (hS : IsPreconnected S)
    (hcover : S ⊆ ⋃ i, Q i) (howner : Function.Injective owner)
    (htouch : ∀ a : H, (S ∩ Q (owner a)).Nonempty)
    (hocc : ∀ i, (S ∩ Q i).Nonempty → ∃ a : H, owner a = i)
    (hoverlap : ∀ a b : H, a ≠ b → (S ∩ (Q (owner a) ∩ Q (owner b))).Nonempty →
      r a = b ∨ r b = a) :
    ∀ a b : H, ∃ m : ℕ, (r^[m]) a = b := by
  intro a b
  let P : H → Prop := fun d => ∃ m : ℕ, (r^[m]) a = d
  have hstep (d : H) (hd : P d) : P (r d) := by
    obtain ⟨m,hm⟩ := hd
    exact ⟨m+1,by rw [Function.iterate_succ_apply',hm]⟩
  have h := local_label_constant Q S owner r hc hS hcover howner htouch hocc hoverlap
    P (forward_iff r hinj P hstep) a b
  exact h.mp ⟨0,rfl⟩

/-- Exact subdivision covers even the raw vertices, not only nonvertex
points. This interface is useful for the incident-owner fiber. -/
theorem raw_cell_cover (V : Finset Plane) (a b : Plane) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V)
    (ha : a ∈ V) (hb : b ∈ V) (x : Plane) (hx : x ∈ edgeSet a b) :
    ∃ c : ParamCell s, x ∈ cellSet a b c := by
  have h0 : 0 ∈ s := (hs 0).mpr ⟨le_refl _,zero_le_one,by simpa [edgePoint] using ha⟩
  have h1 : 1 ∈ s := (hs 1).mpr ⟨zero_le_one,le_refl _,by simpa [edgePoint] using hb⟩
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨u,hu,w,hw,hut,htw,huw,hgap⟩ :=
    ExactEdgeSubdivision.closed_cell_cover s h0 h1 t ht.1 ht.2
  exact ⟨⟨(⟨u,hu⟩,⟨w,hw⟩),huw,hgap⟩,t,⟨hut,htw⟩,rfl⟩

theorem boundary_cell_cover {I : Type*} (Q : I → Set Plane)
    (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (s : ∀ i, Fin (n i) → Finset ℝ) (V : Finset Plane)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) (i : I) (x : Plane)
    (hx : x ∈ frontier (Q i)) :
    ∃ d : Occurrence n s, d.1 = i ∧ x ∈ occurrenceSet v s d := by
  rw [hb i] at hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] at hk
  obtain ⟨c,hc⟩ := raw_cell_cover V _ _ (s i k) (hex i k)
    (hvmem i k) (hvmem i (ProblemStatement.next k)) x hk
  exact ⟨⟨i,⟨k,c⟩⟩,rfl,hc⟩


theorem smallBox_eq_ball (p : Plane) (r : ℝ) :
    smallBox p r = Metric.ball p r := by
  ext z
  simp only [smallBox,mem_prod,mem_Ioo,Metric.mem_ball,Prod.dist_eq,Real.dist_eq,
    max_lt_iff,abs_lt]
  constructor <;> rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem punctured_ball (p : Plane) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball p r \ {p}) := by
  rw [← smallBox_eq_ball]
  exact punctured_box p hr

end
end PolygonDissection.LocalRotationCover
