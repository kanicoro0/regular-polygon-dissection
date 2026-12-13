import PolygonDissection.CellOwnerWitness

open Set
namespace PolygonDissection.CellFaceOrder
open CellOwnerWitness GeometricSubdivision LocalPolygonGeometry
noncomputable section

/-- Recover the two actual endpoints from the closed cell and common
vertex set, without comparing affine coordinates of different raw edges. -/
theorem cell_vertices (V : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V)
    (c : ParamCell s) :
    cellSet a b c ∩ (V : Set (ℝ × ℝ)) =
      {edgePoint a b (lower c), edgePoint a b (upper c)} := by
  have hl := (hs (lower c)).mp c.val.1.property
  have hu := (hs (upper c)).mp c.val.2.property
  have hlu : lower c < upper c := c.property.1
  ext x
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hV⟩
    rcases eq_or_lt_of_le ht.1 with he | hlt
    · rw [← he]
      simp
    rcases eq_or_lt_of_le ht.2 with he | hlt'
    · rw [he]
      simp
    exact False.elim (c.property.2 t
      ((hs t).mpr ⟨le_trans hl.1 ht.1,le_trans ht.2 hu.2.1,hV⟩) ⟨hlt,hlt'⟩)
  · intro hx
    rcases Set.mem_insert_iff.mp hx with he | he
    · rw [he]
      exact ⟨⟨lower c,⟨le_refl _,hlu.le⟩,rfl⟩,hl.2.2⟩
    · rw [Set.mem_singleton_iff.mp he]
      exact ⟨⟨upper c,⟨hlu.le,le_refl _⟩,rfl⟩,hu.2.2⟩

/-- Every member strictly below the last parameter determines a cell. -/
theorem exists_lower (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (t : ℝ) (ht : t ∈ s) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ c : ParamCell s, lower c = t := by
  obtain ⟨u,hu,w,hw,hut,htw,huw,hgap⟩ :=
    exists_consecutive_cell s h0 h1 t ht0 ht1
  have he : u = t := by
    rcases eq_or_lt_of_le hut with he | hlt
    · exact he
    · exact False.elim (hgap t ht ⟨hlt,htw⟩)
  exact ⟨⟨(⟨u,hu⟩,⟨w,hw⟩),huw,hgap⟩,he⟩

/-- The upper parameter also determines the cell. -/
theorem upper_injective (s : Finset ℝ) :
    Function.Injective (upper : ParamCell s → ℝ) := by
  intro c d h
  have he : lower c = lower d := by
    rcases lt_trichotomy (lower c) (lower d) with hcd | he | hdc
    · apply False.elim
      apply c.property.2 (lower d) d.val.1.property
      refine ⟨hcd,?_⟩
      change lower d < upper c
      rw [h]
      exact d.property.1
    · exact he
    · apply False.elim
      apply d.property.2 (lower c) c.val.1.property
      refine ⟨hdc,?_⟩
      change lower c < upper d
      rw [← h]
      exact c.property.1
  exact lower_injective s he

abbrev FaceCell {n : ℕ} (s : Fin n → Finset ℝ) :=
  Σ k : Fin n, ParamCell (s k)

def startKey {n : ℕ} {s : Fin n → Finset ℝ} (d : FaceCell s) : Fin n × ℝ :=
  (d.1, lower d.2)

/-- Only the terminal raw parameter is identified with the next raw
edge's initial parameter. No geometric vertex quotient is required. -/
def endKey {n : ℕ} {s : Fin n → Finset ℝ} (d : FaceCell s) : Fin n × ℝ :=
  if upper d.2 = 1 then (ProblemStatement.next d.1, 0)
  else (d.1, upper d.2)

theorem startKey_injective {n : ℕ} (s : Fin n → Finset ℝ) :
    Function.Injective (startKey : FaceCell s → Fin n × ℝ) := by
  rintro ⟨k,c⟩ ⟨l,d⟩ h
  have hkl : k = l := congrArg Prod.fst h
  subst l
  have hcd : c = d := lower_injective (s k) (congrArg Prod.snd h)
  subst d
  rfl

theorem endKey_injective {n : ℕ} (s : Fin n → Finset ℝ)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1) :
    Function.Injective (endKey : FaceCell s → Fin n × ℝ) := by
  rintro ⟨k,c⟩ ⟨l,d⟩ h
  have hcpos : 0 < upper c :=
    lt_of_le_of_lt (hbound k _ c.val.1.property).1 c.property.1
  have hdpos : 0 < upper d :=
    lt_of_le_of_lt (hbound l _ d.val.1.property).1 d.property.1
  by_cases hc : upper c = 1 <;> by_cases hd : upper d = 1
  · have hkl : ProblemStatement.next k = ProblemStatement.next l := by
      simpa only [endKey, hc, hd, if_true] using congrArg Prod.fst h
    have hkl' : k = l := (finRotate n).injective (by
      rw [SimplePolygonLocal.rotate_eq_next, SimplePolygonLocal.rotate_eq_next]
      exact hkl)
    subst l
    have hcd : c = d := upper_injective (s k) (hc.trans hd.symm)
    subst d
    rfl
  · have hz : (0 : ℝ) = upper d := by
      simpa only [endKey, hc, hd, if_true, if_false] using congrArg Prod.snd h
    exact False.elim ((ne_of_gt hdpos) hz.symm)
  · have hz : upper c = (0 : ℝ) := by
      simpa only [endKey, hc, hd, if_true, if_false] using congrArg Prod.snd h
    exact False.elim ((ne_of_gt hcpos) hz)
  · have hkl : k = l := by
      simpa only [endKey, hc, hd, if_false] using congrArg Prod.fst h
    subst l
    have huv : upper c = upper d := by
      simpa only [endKey, hc, hd, if_false] using congrArg Prod.snd h
    have hcd : c = d := upper_injective (s k) huv
    subst d
    rfl

/-- The end key has exactly one following start key. On a finite type,
injectivity of end keys then supplies a permutation, with no predecessor
search or separate sorted-list construction. Single-cycle reachability
is a further assertion, not assumed here. -/
theorem face_successor {n : ℕ} (s : Fin n → Finset ℝ)
    (h0 : ∀ k, 0 ∈ s k) (h1 : ∀ k, 1 ∈ s k)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1) :
    ∃ f : FaceCell s ≃ FaceCell s,
      ∀ d, startKey (f d) = endKey d := by
  classical
  have hnext (d : FaceCell s) : ∃ e : FaceCell s, startKey e = endKey d := by
    rcases d with ⟨k,c⟩
    by_cases hu : upper c = 1
    · let l := ProblemStatement.next k
      obtain ⟨e,he⟩ := exists_lower (s l) (h0 l) (h1 l) 0 (h0 l)
        (le_refl 0) zero_lt_one
      refine ⟨⟨l,e⟩,?_⟩
      simp only [startKey,endKey,hu,if_true,he,l]
    · have ht := hbound k (upper c) c.val.2.property
      obtain ⟨e,he⟩ := exists_lower (s k) (h0 k) (h1 k) (upper c)
        c.val.2.property ht.1 (lt_of_le_of_ne ht.2 hu)
      refine ⟨⟨k,e⟩,?_⟩
      simp only [startKey,endKey,hu,if_false,he]
  choose f hf using hnext
  have hinj : Function.Injective f := by
    intro a b h
    apply endKey_injective s hbound
    rw [← hf a,← hf b,h]
  haveI : Finite (FaceCell s) := by
    dsimp [FaceCell]
    infer_instance
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,hf⟩


/-- A nonempty forward-closed set of raw edge indices is the whole
index set. Only the explicit modulo successor is used. -/
theorem raw_closed_all {n : ℕ} (P : Fin n → Prop)
    (seed : Fin n) (hseed : P seed)
    (hstep : ∀ k, P k → P (ProblemStatement.next k)) :
    ∀ k, P k := by
  classical
  let T := Finset.univ.filter P
  have hT : T.Nonempty := ⟨seed,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hseed⟩⟩
  let k := T.max' hT
  have hk : P k := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
  have hlast : k.val + 1 = n := by
    by_contra h
    have hklt := k.isLt
    have hlt : k.val + 1 < n := by omega
    have hnext : (ProblemStatement.next k).val = k.val + 1 :=
      Nat.mod_eq_of_lt hlt
    have hm : ProblemStatement.next k ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hstep k hk⟩
    have hle : (ProblemStatement.next k).val ≤ k.val :=
      Finset.le_max' T _ hm
    omega
  have hn : 0 < n := Nat.zero_lt_of_lt seed.isLt
  have hzero : (ProblemStatement.next k).val = 0 := by
    change (k.val + 1) % n = 0
    rw [hlast,Nat.mod_self]
  have hbase : ∀ h : 0 < n, P ⟨0,h⟩ := by
    intro h
    have he : ProblemStatement.next k = (⟨0,h⟩ : Fin n) := Fin.ext hzero
    rw [← he]
    exact hstep k hk
  have hall (j : ℕ) : ∀ h : j < n, P ⟨j,h⟩ := by
    induction j with
    | zero => exact hbase
    | succ j ih =>
      intro h
      have hj : j < n := by omega
      have he : ProblemStatement.next (⟨j,hj⟩ : Fin n) = ⟨j+1,h⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt h
      rw [← he]
      exact hstep ⟨j,hj⟩ (ih hj)
  intro j
  exact hall j.val j.isLt

/-- A reached cell in one raw edge forces the initial cell of the
next raw edge to be reached: take the maximum reached lower parameter. -/
theorem face_advance {n : ℕ} (s : Fin n → Finset ℝ)
    (f : FaceCell s → FaceCell s)
    (hf : ∀ d, startKey (f d) = endKey d)
    (P : FaceCell s → Prop) (hstep : ∀ d, P d → P (f d))
    (k : Fin n) (hk : ∃ d : FaceCell s, d.1 = k ∧ P d) :
    ∃ d : FaceCell s, startKey d = (ProblemStatement.next k,0) ∧ P d := by
  classical
  letI : Fintype (FaceCell s) := Fintype.ofFinite _
  let T := (Finset.univ.filter (fun d : FaceCell s => d.1 = k ∧ P d)).image
    (fun d => lower d.2)
  obtain ⟨a,ha,hPa⟩ := hk
  have hT : T.Nonempty :=
    ⟨lower a.2,Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hPa⟩,rfl⟩⟩
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.max'_mem T hT)
  obtain ⟨hdk,hPd⟩ := (Finset.mem_filter.mp hd).2
  have hu : upper d.2 = 1 := by
    by_contra hu
    have hkey : startKey (f d) = (k,upper d.2) := by
      simpa only [endKey,hu,if_false,hdk] using hf d
    have hfk : (f d).1 = k := congrArg Prod.fst hkey
    have hfl : lower (f d).2 = upper d.2 := congrArg Prod.snd hkey
    have hm : lower (f d).2 ∈ T := Finset.mem_image.mpr
      ⟨f d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfk,hstep d hPd⟩,rfl⟩
    have hle := Finset.le_max' T _ hm
    rw [← he,hfl] at hle
    exact (not_lt_of_ge hle) d.2.property.1
  refine ⟨f d,?_,hstep d hPd⟩
  simpa only [endKey,hu,if_true,hdk] using hf d

/-- The successor has no proper nonempty forward-closed subset.
This proves single-cycle reachability without constructing an ordered
list, an orbit enumeration, or a first-return function. -/
theorem face_closed_all {n : ℕ} (s : Fin n → Finset ℝ)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1)
    (f : FaceCell s → FaceCell s)
    (hf : ∀ d, startKey (f d) = endKey d)
    (P : FaceCell s → Prop) (seed : FaceCell s) (hseed : P seed)
    (hstep : ∀ d, P d → P (f d)) :
    ∀ e, P e := by
  classical
  letI : Fintype (FaceCell s) := Fintype.ofFinite _
  have hraw : ∀ k : Fin n, ∃ d : FaceCell s, d.1 = k ∧ P d := by
    apply raw_closed_all (fun k => ∃ d : FaceCell s, d.1 = k ∧ P d)
      seed.1 ⟨seed,rfl,hseed⟩
    intro k hk
    obtain ⟨d,hd,hPd⟩ := face_advance s f hf P hstep k hk
    exact ⟨d,congrArg Prod.fst hd,hPd⟩
  have hfirst (k : Fin n) : ∃ d : FaceCell s, startKey d = (k,0) ∧ P d := by
    let l := (finRotate n).symm k
    have hl : ProblemStatement.next l = k := by
      rw [← SimplePolygonLocal.rotate_eq_next]
      exact (finRotate n).apply_symm_apply k
    obtain ⟨d,hd,hPd⟩ := face_advance s f hf P hstep l (hraw l)
    exact ⟨d,by simpa only [hl] using hd,hPd⟩
  intro e
  obtain ⟨a,ha,hPa⟩ := hfirst e.1
  have he0 := (hbound e.1 _ e.2.val.1.property).1
  by_cases hez : lower e.2 = 0
  · have hkey : startKey a = startKey e := by
      simpa only [startKey,hez] using ha
    exact (startKey_injective s hkey) ▸ hPa
  have hepos : 0 < lower e.2 := lt_of_le_of_ne he0 (Ne.symm hez)
  have helt : lower e.2 < 1 :=
    lt_of_lt_of_le e.2.property.1 (hbound e.1 _ e.2.val.2.property).2
  let T := (Finset.univ.filter (fun d : FaceCell s =>
    d.1 = e.1 ∧ P d ∧ lower d.2 < lower e.2)).image (fun d => lower d.2)
  have hak : a.1 = e.1 := congrArg Prod.fst ha
  have hal : lower a.2 = 0 := congrArg Prod.snd ha
  have hT : T.Nonempty := ⟨lower a.2,Finset.mem_image.mpr
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hak,hPa,by rw [hal]; exact hepos⟩,rfl⟩⟩
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.max'_mem T hT)
  obtain ⟨hdk,hPd,hdlt⟩ := (Finset.mem_filter.mp hd).2
  have hupper : upper d.2 ≤ lower e.2 := by
    by_contra hn
    have hm : lower e.2 ∈ s d.1 := by
      rw [hdk]
      exact e.2.val.1.property
    exact d.2.property.2 _ hm ⟨hdlt,lt_of_not_ge hn⟩
  have hu : upper d.2 ≠ 1 := ne_of_lt (lt_of_le_of_lt hupper helt)
  have hkey : startKey (f d) = (e.1,upper d.2) := by
    simpa only [endKey,hu,if_false,hdk] using hf d
  have hfk : (f d).1 = e.1 := congrArg Prod.fst hkey
  have hfl : lower (f d).2 = upper d.2 := congrArg Prod.snd hkey
  rcases eq_or_lt_of_le hupper with heq | hlt
  · have hh : startKey (f d) = startKey e := by
      simpa only [startKey,heq] using hkey
    exact (startKey_injective s hh) ▸ hstep d hPd
  · have hm : lower (f d).2 ∈ T := Finset.mem_image.mpr
      ⟨f d,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hfk,hstep d hPd,by rw [hfl]; exact hlt⟩,rfl⟩
    have hle := Finset.le_max' T _ hm
    rw [← he,hfl] at hle
    exact False.elim ((not_lt_of_ge hle) d.2.property.1)

/-- Explicit orbit consequence of the forward-closed-set argument. -/
theorem face_iterate_reaches {n : ℕ} (s : Fin n → Finset ℝ)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1)
    (f : FaceCell s → FaceCell s)
    (hf : ∀ d, startKey (f d) = endKey d)
    (a b : FaceCell s) : ∃ m : ℕ, (f^[m]) a = b := by
  apply face_closed_all s hbound f hf (fun d => ∃ m : ℕ, (f^[m]) a = d)
    a ⟨0,rfl⟩
  rintro d ⟨m,hm⟩
  exact ⟨m+1,by rw [Function.iterate_succ_apply',hm]⟩

def keyPoint {n : ℕ} (v : Fin n → ℝ × ℝ) (k : Fin n × ℝ) : ℝ × ℝ :=
  edgePoint (v k.1) (v (ProblemStatement.next k.1)) k.2

def startPoint {n : ℕ} (v : Fin n → ℝ × ℝ)
    {s : Fin n → Finset ℝ} (d : FaceCell s) : ℝ × ℝ :=
  keyPoint v (startKey d)

def endPoint {n : ℕ} (v : Fin n → ℝ × ℝ)
    {s : Fin n → Finset ℝ} (d : FaceCell s) : ℝ × ℝ :=
  edgePoint (v d.1) (v (ProblemStatement.next d.1)) (upper d.2)

theorem endKey_point {n : ℕ} (v : Fin n → ℝ × ℝ)
    {s : Fin n → Finset ℝ} (d : FaceCell s) :
    keyPoint v (endKey d) = endPoint v d := by
  by_cases hu : upper d.2 = 1
  · simp [keyPoint,endKey,endPoint,hu,edgePoint] <;> ring
  · simp [keyPoint,endKey,endPoint,hu]

theorem face_successor_endpoint {n : ℕ} (v : Fin n → ℝ × ℝ)
    {s : Fin n → Finset ℝ} (f : FaceCell s → FaceCell s)
    (hf : ∀ d, startKey (f d) = endKey d) (d : FaceCell s) :
    startPoint v (f d) = endPoint v d := by
  rw [startPoint,hf d,endKey_point]


/-- Each geometric vertex occurs as a start point only once within a
face. An endpoint at raw parameter 1 is represented by the next raw
edge, not by the current raw edge. -/
theorem startPoint_injective {n : ℕ} (v : Fin n → ℝ × ℝ)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (s : Fin n → Finset ℝ)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1) :
    Function.Injective (startPoint v : FaceCell s → ℝ × ℝ) := by
  have hneq (k : Fin n) : v k ≠ v (ProblemStatement.next k) := by
    intro h
    exact SimplePolygonLocal.next_ne_self hn k ((hv h).symm)
  have hlt (d : FaceCell s) : lower d.2 < 1 :=
    lt_of_lt_of_le d.2.property.1 (hbound d.1 _ d.2.val.2.property).2
  have hraw (d : FaceCell s) : startPoint v d ∈ ProblemStatement.edge v d.1 := by
    rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨lower d.2,⟨(hbound d.1 _ d.2.val.1.property).1,(hlt d).le⟩,rfl⟩
  have hnotlast (d : FaceCell s) : startPoint v d ≠ v (ProblemStatement.next d.1) := by
    intro h
    have he : edgePoint (v d.1) (v (ProblemStatement.next d.1)) (lower d.2) =
        edgePoint (v d.1) (v (ProblemStatement.next d.1)) 1 := by
      change startPoint v d = _
      rw [h]
      simp [edgePoint] <;> ring
    exact (ne_of_lt (hlt d)) (edgePoint_injective _ _ (hneq d.1) he)
  intro d e h
  have hde : d.1 = e.1 := by
    by_contra hn'
    obtain ⟨hd,he⟩ := hs d.1 e.1 hn' (startPoint v d)
      ⟨hraw d,h.symm ▸ hraw e⟩
    have hds : startPoint v d = v d.1 := hd.resolve_right (hnotlast d)
    have hes : startPoint v d = v e.1 :=
      he.resolve_right (fun he' => hnotlast e (h.symm.trans he'))
    exact hn' (hv (hds.symm.trans hes))
  rcases d with ⟨k,c⟩
  rcases e with ⟨l,d⟩
  change k = l at hde
  subst l
  have hcd : lower c = lower d := edgePoint_injective _ _ (hneq k) h
  exact startKey_injective s (Prod.ext rfl hcd)

/-- Equal closed cell occurrences have equal unordered endpoint sets,
using their shared raw vertex set rather than any affine transport. -/
theorem occurrence_endpoint_pair {I : Type*} {n : I → ℕ}
    (v : ∀ i, Fin (n i) → ℝ × ℝ) (s : ∀ i, Fin (n i) → Finset ℝ)
    (V : Finset (ℝ × ℝ))
    (hs : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d e : Occurrence n s) (he : occurrenceSet v s d = occurrenceSet v s e) :
    ({startPoint (v d.1) d.2,endPoint (v d.1) d.2} : Set (ℝ × ℝ)) =
      {startPoint (v e.1) e.2,endPoint (v e.1) e.2} := by
  have h := congrArg (fun C : Set (ℝ × ℝ) => C ∩ (V : Set (ℝ × ℝ))) he
  change cellSet (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) d.2.2 ∩
      (V : Set (ℝ × ℝ)) =
    cellSet (v e.1 e.2.1) (v e.1 (ProblemStatement.next e.2.1)) e.2.2 ∩
      (V : Set (ℝ × ℝ)) at h
  rw [cell_vertices V _ _ _ (hs d.1 d.2.1) d.2.2,
    cell_vertices V _ _ _ (hs e.1 e.2.1) e.2.2] at h
  exact h

theorem endpoints_same_or_swapped {X : Type*} (a b c d : X)
    (hab : a ≠ b) (h : ({a,b} : Set X) = {c,d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c,d} : Set X) := h ▸ (by simp : a ∈ ({a,b} : Set X))
  have hb : b ∈ ({c,d} : Set X) := h ▸ (by simp : b ∈ ({a,b} : Set X))
  have ha' : a = c ∨ a = d := by simpa using ha
  have hb' : b = c ∨ b = d := by simpa using hb
  rcases ha' with hac | had
  · exact Or.inl ⟨hac,hb'.resolve_left (fun hbc => hab (hac.trans hbc.symm))⟩
  · exact Or.inr ⟨had,hb'.resolve_right (fun hbd => hab (had.trans hbd.symm))⟩

end
end PolygonDissection.CellFaceOrder
