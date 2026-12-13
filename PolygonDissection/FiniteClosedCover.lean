import Mathlib.Topology.Connected.Basic

/-!
Finite closed covers with labels constant on overlaps.
Standalone lemmas, Mathlib v4.19.0.
The two-set connectedness lemma and finite closed union API were
checked against the tagged Mathlib source. No root import is added.
-/

open Set
namespace PolygonDissection.FiniteClosedCover

/-- No relative topology, disjoint family, or connectedness of the
covering sets is required. Compatibility need only hold on J. -/
theorem label_constant {X I L : Type*} [TopologicalSpace X] [Finite I]
    (J : Set X) (E : I → Set X) (c : I → L)
    (hJ : IsPreconnected J) (hc : ∀ i, IsClosed (E i))
    (hcover : J ⊆ ⋃ i, E i)
    (hcompat : ∀ i j x, x ∈ J → x ∈ E i → x ∈ E j → c i = c j)
    {i j : I} (hi : (J ∩ E i).Nonempty) (hj : (J ∩ E j).Nonempty) :
    c i = c j := by
  classical
  by_contra hne
  let A : Set X := ⋃ k, if c k = c i then E k else ∅
  let B : Set X := ⋃ k, if c k = c i then ∅ else E k
  have hA : IsClosed A := by
    apply isClosed_iUnion_of_finite
    intro k
    by_cases hk : c k = c i <;> simp [hk, hc k]
  have hB : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro k
    by_cases hk : c k = c i <;> simp [hk, hc k]
  have hAB : J ⊆ A ∪ B := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hx)
    by_cases he : c k = c i
    · exact Or.inl (mem_iUnion.mpr ⟨k,by simpa [he] using hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k,by simpa [he] using hk⟩)
  obtain ⟨x,hxJ,hxi⟩ := hi
  obtain ⟨y,hyJ,hyj⟩ := hj
  have hxA : x ∈ A := mem_iUnion.mpr ⟨i,by simpa using hxi⟩
  have hne' : c j ≠ c i := fun h => hne h.symm
  have hyB : y ∈ B := mem_iUnion.mpr ⟨j,by simpa [hne'] using hyj⟩
  obtain ⟨z,hzJ,hzA,hzB⟩ :=
    isPreconnected_closed_iff.mp hJ A B hA hB hAB
      ⟨x,hxJ,hxA⟩ ⟨y,hyJ,hyB⟩
  obtain ⟨k,hzk⟩ := mem_iUnion.mp hzA
  obtain ⟨l,hzl⟩ := mem_iUnion.mp hzB
  by_cases hk : c k = c i
  · by_cases hl : c l = c i
    · simp [hl] at hzl
    · have hke : z ∈ E k := by simpa [hk] using hzk
      have hle : z ∈ E l := by simpa [hl] using hzl
      exact hl ((hcompat k l z hzJ hke hle).symm.trans hk)
  · simp [hk] at hzk

/-- The special case used to identify the unique other raw edge and
the unique true edge containing an open segment. -/
theorem unique_cover {X I : Type*} [TopologicalSpace X] [Finite I]
    (J : Set X) (E : I → Set X) (hJ : IsPreconnected J)
    (hne : J.Nonempty) (hc : ∀ i, IsClosed (E i))
    (hcover : J ⊆ ⋃ i, E i)
    (hcompat : ∀ i j x, x ∈ J → x ∈ E i → x ∈ E j → i = j) :
    ∃! i, J ⊆ E i := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hy)
    have he : i = j :=
      label_constant J E id hJ hc hcover hcompat ⟨x,hx,hi⟩ ⟨y,hy,hj⟩
    exact he.symm ▸ hj
  · intro j hj
    exact hcompat j i x hx (hj hx) hi


/-- Apply the closed cover directly to cell occurrences, not to raw edges.
The open part of a cell is its complement of the common vertex set.
The pointwise second occurrence is supplied by the geometric owner and
subdivision lemmas. No affine change of parameter between two edges is
needed to deduce equality of the closed cells. -/
theorem unique_cell_partner {X D : Type*} [TopologicalSpace X] [Finite D]
    (V : Set X) (C : D → Set X)
    (hc : ∀ d, IsClosed (C d))
    (hconn : ∀ d, IsPreconnected (C d \ V))
    (hne : ∀ d, (C d \ V).Nonempty)
    (hclosure : ∀ d, closure (C d \ V) = C d)
    (htwo : ∀ d x, x ∈ C d \ V →
      ∃! e, e ≠ d ∧ x ∈ C e) (d : D) :
    ∃! e, e ≠ d ∧ C e = C d := by
  classical
  have hsub (a : D) : ∃ e : {e : D // e ≠ a}, C a \ V ⊆ C e.val := by
    have hcover : C a \ V ⊆ ⋃ e : {e : D // e ≠ a}, C e.val := by
      intro x hx
      obtain ⟨e, he, _⟩ := htwo a x hx
      exact mem_iUnion.mpr ⟨⟨e, he.1⟩, he.2⟩
    have hcompat (i j : {e : D // e ≠ a}) (x : X)
        (hx : x ∈ C a \ V) (hi : x ∈ C i.val) (hj : x ∈ C j.val) :
        i = j := by
      obtain ⟨e, _, hu⟩ := htwo a x hx
      exact Subtype.ext ((hu i.val ⟨i.property, hi⟩).trans
        (hu j.val ⟨j.property, hj⟩).symm)
    obtain ⟨e, he, _⟩ := unique_cover (C a \ V)
      (fun e : {e : D // e ≠ a} => C e.val) (hconn a) (hne a)
      (fun e => hc e.val) hcover hcompat
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hsub d
  have hforward : C d ⊆ C e.val := by
    have h := closure_minimal he (hc e.val)
    rwa [hclosure d] at h
  obtain ⟨x, hx⟩ := hne d
  have hxe : x ∈ C e.val \ V := ⟨he hx, hx.2⟩
  obtain ⟨f, hf⟩ := hsub e.val
  obtain ⟨g, _, hg⟩ := htwo e.val x hxe
  have hfd : f.val = d :=
    (hg f.val ⟨f.property, hf hxe⟩).trans
      (hg d ⟨fun h => e.property h.symm, hx.1⟩).symm
  have hback : C e.val ⊆ C d := by
    have h := closure_minimal hf (hc f.val)
    rwa [hclosure e.val, hfd] at h
  refine ⟨e.val, ⟨e.property, le_antisymm hback hforward⟩, ?_⟩
  intro b hb
  obtain ⟨k, _, hk⟩ := htwo d x hx
  have hxb : x ∈ C b := hb.2.symm ▸ hx.1
  exact (hk b ⟨hb.1, hxb⟩).trans (hk e.val ⟨e.property, he hx⟩).symm

/-- The two occurrences of a closed cell are paired by an involution.
This is the unoriented twin; the geometric orientation law is separate. -/
theorem cell_partner_involution {X D : Type*} [TopologicalSpace X] [Finite D]
    (V : Set X) (C : D → Set X)
    (hc : ∀ d, IsClosed (C d))
    (hconn : ∀ d, IsPreconnected (C d \ V))
    (hne : ∀ d, (C d \ V).Nonempty)
    (hclosure : ∀ d, closure (C d \ V) = C d)
    (htwo : ∀ d x, x ∈ C d \ V →
      ∃! e, e ≠ d ∧ x ∈ C e) :
    ∃ t : D → D, Function.Involutive t ∧
      ∀ d, t d ≠ d ∧ C (t d) = C d := by
  classical
  let H := fun d => unique_cell_partner V C hc hconn hne hclosure htwo d
  let t : D → D := fun d => Classical.choose (H d)
  have ht (d : D) : (t d ≠ d ∧ C (t d) = C d) ∧
      ∀ b, (b ≠ d ∧ C b = C d) → b = t d :=
    Classical.choose_spec (H d)
  refine ⟨t, ?_, fun d => (ht d).1⟩
  intro d
  exact ((ht (t d)).2 d
    ⟨fun h => (ht d).1.1 h.symm, (ht d).1.2.symm⟩).symm


/-- A unique intermediate occurrence and a unique finer occurrence over it
give a unique finer occurrence directly. Use first for raw edges within a
region, then for consecutive parameter cells within that raw edge. -/
theorem unique_occurrence_of_unique_intermediate {D E : Type*}
    (raw : D → E) (P : D → Prop) (R : E → Prop)
    (hmem : ∀ d, P d → R (raw d))
    (hraw : ∃! e, R e)
    (hfiber : ∀ e, R e → ∃! d, raw d = e ∧ P d) :
    ∃! d, P d := by
  obtain ⟨e, he, huniq⟩ := hraw
  obtain ⟨d, hd, hduniq⟩ := hfiber e he
  refine ⟨d, hd.2, ?_⟩
  intro b hb
  exact hduniq b ⟨huniq (raw b) (hmem b hb), hb⟩

/-- Two owning labels, each represented by a unique occurrence at the
point, imply precisely one other occurrence. The owner need not be
decidable and the occurrence type need not be finite. -/
theorem unique_other_of_two_owners {D L : Type*}
    (owner : D → L) (P : D → Prop) (Q : L → Prop)
    (hmem : ∀ d, P d → Q (owner d))
    (hfiber : ∀ i, Q i → ∃! d, owner d = i ∧ P d)
    (htwo : ∃ i j, i ≠ j ∧ ∀ k, Q k ↔ k = i ∨ k = j)
    (d : D) (hd : P d) :
    ∃! e, e ≠ d ∧ P e := by
  obtain ⟨i, j, hij, hQ⟩ := htwo
  have hsame (b : D) (h : owner b = owner d) (hb : P b) : b = d := by
    obtain ⟨c, _, hc⟩ := hfiber (owner d) (hmem d hd)
    exact (hc b ⟨h, hb⟩).trans (hc d ⟨rfl, hd⟩).symm
  have hother : ∃! k, k ≠ owner d ∧ Q k := by
    rcases (hQ (owner d)).mp (hmem d hd) with hi | hj
    · rw [hi]
      refine ⟨j, ⟨fun h => hij h.symm, (hQ j).mpr (Or.inr rfl)⟩, ?_⟩
      intro k hk
      exact ((hQ k).mp hk.2).resolve_left hk.1
    · rw [hj]
      refine ⟨i, ⟨hij, (hQ i).mpr (Or.inl rfl)⟩, ?_⟩
      intro k hk
      exact ((hQ k).mp hk.2).resolve_right hk.1
  obtain ⟨k, hk, hkuniq⟩ := hother
  obtain ⟨e, he, heuniq⟩ := hfiber k hk.2
  refine ⟨e, ⟨?_, he.2⟩, ?_⟩
  · intro h
    exact hk.1 (he.1.symm.trans (congrArg owner h))
  · intro b hb
    have hn : owner b ≠ owner d := fun h => hb.1 (hsame b h hb.2)
    exact heuniq b ⟨hkuniq (owner b) ⟨hn, hmem b hb.2⟩, hb.2⟩

/-- The actual owner-to-twin interface. Off the common vertex set, each
boundary label has exactly one occurrence, and each occurring boundary
point has exactly two labels. The remaining hypotheses describe individual
nondegenerate cells; no matching, orientation or global incidence is assumed. -/
theorem cell_partner_of_two_owners {X D L : Type*}
    [TopologicalSpace X] [Finite D]
    (V : Set X) (C : D → Set X) (B : L → Set X) (owner : D → L)
    (hc : ∀ d, IsClosed (C d))
    (hconn : ∀ d, IsPreconnected (C d \ V))
    (hne : ∀ d, (C d \ V).Nonempty)
    (hclosure : ∀ d, closure (C d \ V) = C d)
    (hmem : ∀ d x, x ∈ C d → x ∈ B (owner d))
    (hfiber : ∀ i x, x ∉ V → x ∈ B i →
      ∃! d, owner d = i ∧ x ∈ C d)
    (howners : ∀ i x, x ∉ V → x ∈ B i →
      ∃ j k, j ≠ k ∧ ∀ l, x ∈ B l ↔ l = j ∨ l = k) :
    ∃ t : D → D, Function.Involutive t ∧
      ∀ d, t d ≠ d ∧ C (t d) = C d ∧ owner (t d) ≠ owner d := by
  have htwo (d : D) (x : X) (hx : x ∈ C d \ V) :
      ∃! e, e ≠ d ∧ x ∈ C e :=
    unique_other_of_two_owners owner (fun e => x ∈ C e) (fun i => x ∈ B i)
      (fun e he => hmem e x he)
      (fun i hi => hfiber i x hx.2 hi)
      (howners (owner d) x hx.2 (hmem d x hx.1)) d hx.1
  obtain ⟨t, ht, hpair⟩ := cell_partner_involution V C hc hconn hne hclosure htwo
  refine ⟨t, ht, fun d => ⟨(hpair d).1, (hpair d).2, ?_⟩⟩
  intro heq
  obtain ⟨x, hx⟩ := hne d
  obtain ⟨b, _, hb⟩ := hfiber (owner d) x hx.2 (hmem d x hx.1)
  have hxt : x ∈ C (t d) := (hpair d).2.symm ▸ hx.1
  have htd : t d = d := (hb (t d) ⟨heq, hxt⟩).trans (hb d ⟨rfl, hx.1⟩).symm
  exact (hpair d).1 htd

end PolygonDissection.FiniteClosedCover
