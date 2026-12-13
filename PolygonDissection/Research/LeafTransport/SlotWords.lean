import PolygonDissection.Research.LeafTransport.Words
import PolygonDissection.LeafSlotPairing

/-! # Both ends of a true edge read the same sequence of edge occurrences -/
namespace PolygonDissection.Research.LeafTransport
open AlternatingLeaf LeafPairTransport LeafSlotPairing
section
variable {D E : Type*} (C I : D → D) (C' I' : E → E) (π : D → E)
    (hc : ∀ d, π (C d) = C' (π d)) (hi : ∀ d, π (I d) = I' (π d))

include hc hi in
theorem map_alt (d : D) (n : ℕ) : π (alt C I d n) = alt C' I' (π d) n := by
  induction n with
  | zero => rfl
  | succ n ih => by_cases h : n % 2 = 0 <;> simp [alt,h,hc,hi,ih]

include hc hi in
theorem map_crossings (d : D) (n : ℕ) :
    (crossings C I d n).map π = crossings C' I' (π d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n % 2 = 0 <;> simp [crossings,h, ih,map_alt C I C' I' π hc hi]

include hc hi in
theorem map_hit [Finite D] [Finite E] (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hC' : Function.Involutive C') (hI' : Function.Involutive I')
    (hf : ∀ d, I d = d ↔ I' (π d) = π d) (d : Leaf I) :
    hit C I hC hI d.val d.property =
      hit C' I' hC' hI' (π d.val) ((hf _).mp d.property) := by
  have eqAt (n : ℕ) :
      I (alt C I d.val n) = alt C I d.val n ↔
      I' (alt C' I' (π d.val) n) = alt C' I' (π d.val) n := by
    simpa only [map_alt C I C' I' π hc hi] using hf (alt C I d.val n)
  have h := hit_spec C I hC hI d.val d.property
  have h' := hit_spec C' I' hC' hI' (π d.val) ((hf _).mp d.property)
  apply le_antisymm <;> apply le_of_not_gt <;> intro hlt
  · exact hit_min C I hC hI _ _ hlt h'.1 ((eqAt _).mpr h'.2)
  · exact hit_min C' I' hC' hI' _ _ hlt h.1 ((eqAt _).mp h.2)

end
/-- Before geometric elimination, both endpoint bits give the same entire
base itinerary. The bit still belongs to each slot in the unprojected word. -/
theorem slot_crossings [Finite X] (C I : X → X) (rev : X → Bool)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hr : ∀ x, rev (C x) = rev x) (a : Leaf I) (b : Bool) :
    let L := lift C rev
    let K := lift I (exactReverse I)
    let hL := lift_involutive C rev hC hr
    let hK := lift_involutive I (exactReverse I) hI (exactReverse_invariant I hI)
    let d := (a.val,b)
    (crossings L K d (hit L K hL hK d ((exactLift_fixed I d).mpr a.property))).map Prod.fst =
      crossings C I a.val (hit C I hC hI a.val a.property) := by
  dsimp only
  rw [map_crossings _ _ C I Prod.fst (fun _ => rfl) (fun _ => rfl)]
  congr 1
  exact map_hit _ _ C I Prod.fst (fun _ => rfl) (fun _ => rfl) _ _ _ _ (exactLift_fixed I)
    ⟨(a.val,b),(exactLift_fixed I _).mpr a.property⟩
end PolygonDissection.Research.LeafTransport
