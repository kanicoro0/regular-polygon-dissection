import PolygonDissection.Research.RowGraph.PairPeriod
import PolygonDissection.Research.RowGraph.Matching
import PolygonDissection.LeafActualPairing
import PolygonDissection.LeafRealPieces
import PolygonDissection.Research.RowGraph.AngularEuler

/-! # Paired occurrences supplied by actual true-edge systems

First pair any given indexing of the free edges, retaining both endpoint
witnesses. Number the resulting two-cycles only when requested. -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafActualCongruence LeafPairTransport LeafSlotPairing
open scoped Classical
noncomputable section

/-- Follow the same base path at both endpoints. No assumption on
fixed points, finiteness or even involutivity is needed for the lift. -/
theorem lift_both {X : Type*} {C I : X → X} (r s : X → Bool) {x y}
    (path : Reach C I x y) :
    ∃ t, ∀ b, Reach (lift C r) (lift I s) (x,b) (y,xor b t) := by
  induction path with
  | refl => exact ⟨false,fun b => by simp only [Bool.xor_false]; exact .refl⟩
  | @tail u v _ e ih =>
    obtain ⟨t,h⟩ := ih
    rcases e with rfl|rfl
    · exact ⟨xor t (r u),fun b => (h b).tail (.inl (by rw [← Bool.xor_assoc]; rfl))⟩
    · exact ⟨xor t (s u),fun b => (h b).tail (.inr (by rw [← Bool.xor_assoc]; rfl))⟩

universe u v
section Systems
variable {K : Type*} {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] {P Q : K → Set Plane}
variable (S : EdgeSystem P X) (T : EdgeSystem Q Y)
local notation "p" => LeafActualPairing.p S T
local notation "q" => LeafActualPairing.q S T
local notation "J" => LeafActualPairing.I S T

open LeafTrueEdges LeafGeometricPairing

omit [Fintype X] [Fintype Y] in
/-- The pairing of the given free edges, before any numbering into
two-cycles. Both flags of each edge travel along a common path. -/
theorem pair_free_edges [Finite X] [Finite Y] {A : Type*} (g : A ≃ Leaf J)
    (hu : ∀ a b c, opposite p q placement a b → opposite p q placement a c → b = c)
    (f : K → RigidMotion) (hf : ∀ i, (f i).toEquiv '' P i = Q i) :
    ∃ (m : A → A) (r : A → Bool), Function.Involutive m ∧ (∀ x, m x ≠ x) ∧
      (∀ x, r (m x) = r x) ∧
      (∀ x, sqDist (p (g (m x)).val) (q (g (m x)).val) = sqDist (p (g x).val) (q (g x).val)) ∧
      ∀ x b, Reach (lift (LeafActualPairing.C S T f hf) (LeafActualPairing.revC S T f hf))
        (lift J (exactReverse J)) ((g x).val,b) ((g (m x)).val,xor b (r x)) := by
  let C := LeafActualPairing.C S T f hf
  let v := LeafActualPairing.revC S T f hf
  have c : Function.Involutive C := across_involutive _
  have i : Function.Involutive J := overlap_involutive _ _ _ hu
  have other := PairPeriod.finite _ _ c i (across_free _)
  let m x := g.symm (partner C J other (g x))
  have mate (x) : g (m x) = partner C J other (g x) := g.apply_symm_apply _
  have inv : Function.Involutive m := fun x => g.injective (by
    rw [mate,mate,partner_involutive _ _ c i other])
  have ne (x) : m x ≠ x := fun h =>
    (partner_spec C J other (g x)).1 ((mate x).symm.trans (congrArg g h))
  have path (x) : Reach C J (g x).val (g (m x)).val := by
    rw [mate]; exact (partner_spec _ _ other _).2
  choose r runs using fun x => lift_both v (exactReverse J) (path x)
  refine ⟨m,r,inv,ne,?_,fun x => reach_invariant C J (fun a => sqDist (p a) (q a))
    (across_length _ S.p S.q T.p T.q (congrEquiv_length _ _ _ hf))
    (overlap_length _ _ _ hu) (path x),runs⟩
  -- The induced slot matching squares to the identity. Reading
  -- its second coordinate gives symmetry of the reversal bit.
  have a := lift_involutive C v c (across_reverse _ _)
  have b := lift_involutive J (exactReverse J) i (exactReverse_invariant _ i)
  have u := PairPeriod.finite _ _ a b
    (fun d e => across_free _ d.1 (congrArg Prod.fst e))
  let slot (x : A) (t : Bool) : Leaf (lift J (exactReverse J)) :=
    ⟨((g x).val,t),(exactLift_fixed _ _).mpr (g x).property⟩
  have ends (x t) : partner _ _ u (slot x t) = slot (m x) (xor t (r x)) :=
    partner_eq _ _ u _ _ (fun h => ne x (g.injective (Subtype.ext
      (congrArg Prod.fst (congrArg Subtype.val h))))) (runs x t)
  intro x
  have eq := partner_involutive _ _ a b u (slot x false)
  rw [ends x false,ends] at eq
  have h : xor (xor false (r x)) (r (m x)) = false := congrArg Prod.snd (congrArg Subtype.val eq)
  rw [Bool.false_xor] at h
  exact Bool.xor_right_inj.mp (h.trans (Bool.xor_self _).symm)

omit [Fintype X] [Fintype Y] in
theorem free_positive (x : Leaf J) : 0 < sqDist (p x.val) (q x.val) := by
  have ne : p x.val ≠ q x.val := by
    cases x.val with
    | inl a => exact (S.edge a).1
    | inr b => exact (T.edge b).1
  unfold sqDist
  have h : (p x.val).1 - (q x.val).1 ≠ 0 ∨ (p x.val).2 - (q x.val).2 ≠ 0 := by
    by_contra! h
    exact ne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  rcases h with h|h <;> nlinarith [sq_pos_of_ne_zero h,
    sq_nonneg ((p x.val).1 - (q x.val).1),sq_nonneg ((p x.val).2 - (q x.val).2)]

/-- Both endpoints of each pair are transported through the existing
alternating reach relation with the same reversal bit. No bound on the
number of owners or vertices is used. -/
theorem actual_occurrences (V W : Finset Plane)
    (hP : ∀ i, IsClosed (P i)) (hQ : ∀ i, IsClosed (Q i))
    (hp : ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ P i → z ∈ P j → z ∈ P k → k = i ∨ k = j)
    (hq : ∀ z ∉ W, ∀ i j k, i ≠ j → z ∈ Q i → z ∈ Q j → z ∈ Q k → k = i ∨ k = j)
    (f : K → RigidMotion) (hf : ∀ i, (f i).toEquiv '' P i = Q i) :
    ∃ E : Type (max u v), Finite E ∧ ∃ (g : Occ E ≃ Leaf J) (L : E → ℝ) (rev : E → Bool),
      (∀ e, 0 < L e) ∧
      (∀ i, Real.sqrt (sqDist (p (g i).val) (q (g i).val)) = L i.1) ∧
      (∀ i b, Reach
        (lift (LeafActualPairing.C S T f hf) (LeafActualPairing.revC S T f hf))
        (lift J (exactReverse J)) ((g i).val,b)
        ((g (mate i)).val,xor b (rev i.1))) := by
  obtain ⟨m,r,inv,free,matchRev,length,both⟩ :=
    pair_free_edges S T (Equiv.refl _)
      (LeafActualPairing.combined_opposite_unique S T V W hP hQ hp hq) f hf
  simp only [Equiv.refl_apply] at length both
  obtain ⟨E,fin,g,flip⟩ := enumerate m inv free
  refine ⟨E,fin,g,(fun e => Real.sqrt (sqDist (p (g (e,false)).val) (q (g (e,false)).val))),
    (fun e => r (g (e,false))),fun e => Real.sqrt_pos.mpr (free_positive S T _),?_,?_⟩
  · rintro ⟨e,b⟩
    cases b
    · rfl
    · change Real.sqrt (sqDist (p (g (mate (e,false))).val) (q (g (mate (e,false))).val)) = _
      rw [flip,length]
  · intro i b
    rw [flip]
    have bit : r (g (i.1,false)) = r (g i) := by
      rcases i with ⟨e,s⟩
      cases s
      · rfl
      · change r (g (e,false)) = r (g (mate (e,false)))
        rw [flip,matchRev]
    simpa only [bit] using both (g i) b

end Systems

open LeafRealPieces
variable {K : Type u} [Fintype K] {P Q : K → Set Plane}

/-- Extract a finite true-edge system and the finite exceptional set
from the same subdivision used for the angular Euler formula. -/
theorem subdivision (X : Set Plane) (hX : SimplePolygon X)
    (hp : ∀ i, SimplePolygon (P i)) (cov : (⋃ i, P i) = X)
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    (∃ T : Type u, Finite T ∧ Nonempty (EdgeSystem P T)) ∧
    ∃ V : Finset Plane, ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ P i → z ∈ P j → z ∈ P k → k = i ∨ k = j := by
  obtain ⟨w,_⟩ := Secant.dissection X P hX hp cov dis
  obtain ⟨hc,hr,_,hd⟩ := Secant.exterior_cover X P hX.1.isClosed
    (Secant.simple_regular _ hX) (fun i => (hp i).1.isClosed)
    (fun i => Secant.simple_regular _ (hp i)) cov dis
  refine ⟨⟨RealEdges w.edges Option.some,inferInstance,⟨piecesOnly w.edges⟩⟩,w.vertices,?_⟩
  intro z hz i j k ne hi hj hk
  exact (Secant.at_most_two w.size w.distinct w.boundary w.intersections w.vertex_mem hc hr hd
    z hz (some i) (some j) (some k) (fun eq => ne (Option.some.inj eq)) hi hj hk).imp
    Option.some.inj Option.some.inj

/-- A theorem about actual polygonal covers, before the construction
of rows. Both carriers, both enumerations and all endpoint witnesses
are outputs. The number of pieces is unrestricted. -/
theorem dissection_occurrences (X Y : Set Plane) (hX : SimplePolygon X) (hY : SimplePolygon Y)
    (hp : ∀ i, SimplePolygon (P i)) (hq : ∀ i, SimplePolygon (Q i))
    (covP : (⋃ i, P i) = X) (covQ : (⋃ i, Q i) = Y)
    (disP : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (disQ : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))
    (f : K → RigidMotion) (hf : ∀ i, (f i).toEquiv '' P i = Q i) :
    ∃ U V : Type u, Finite U ∧ Finite V ∧ ∃ (S : EdgeSystem P U) (T : EdgeSystem Q V),
    ∃ E : Type u, Finite E ∧
    ∃ (g : Occ E ≃ Leaf (LeafActualPairing.I S T)) (L : E → ℝ) (rev : E → Bool),
      (∀ e, 0 < L e) ∧
      (∀ i, Real.sqrt (sqDist (LeafActualPairing.p S T (g i).val)
        (LeafActualPairing.q S T (g i).val)) = L i.1) ∧
      (∀ i b, Reach
        (lift (LeafActualPairing.C S T f hf) (LeafActualPairing.revC S T f hf))
        (lift (LeafActualPairing.I S T) (exactReverse (LeafActualPairing.I S T))) ((g i).val,b)
        ((g (mate i)).val,xor b (rev i.1))) := by
  obtain ⟨⟨U,fu,⟨S⟩⟩,M,hm⟩ := subdivision X hX hp covP disP
  obtain ⟨⟨V,fv,⟨T⟩⟩,N,hn⟩ := subdivision Y hY hq covQ disQ
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite V
  exact ⟨U,V,fu,fv,S,T,actual_occurrences S T M N (fun i => (hp i).1.isClosed)
    (fun i => (hq i).1.isClosed) hm hn f hf⟩

end
end PolygonDissection.Research.RowGraph
