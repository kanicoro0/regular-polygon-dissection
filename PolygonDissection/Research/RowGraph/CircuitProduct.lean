import PolygonDissection.Research.RowGraph.ShoreCounts

/-! # The product of directions on odd closed walks -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

variable {X : Type*} [Fintype X]

theorem power_product {F : Type*} [CommGroupWithZero F] {u : F}
    (ne : u ≠ 0) (v : X → F) (h : ∀ x, ∃ n : ℤ, v x = u^n) :
    ∃ n : ℤ, (∏ x, v x) = u^n := by
  choose n eq using h
  refine ⟨∑ x, n x,?_⟩
  suffices ∀ s : Finset X, (∏ x ∈ s, v x) = u^(∑ x ∈ s, n x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s as ih => rw [prod_insert as,sum_insert as,ih,zpow_add₀ ne,eq]

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- On a closed circuit any multiplicative junction weight that
factors in both orders as a product at the two ports can instead
be read once per paired interval. The two factors need not be
units and there is no orientation premise. -/
theorem circuit_product {M : Type*} [CommMonoid M]
    (f g : I × Bool → M) (l : I → M)
    (link : ∀ i, ¬W.gap i →
      f (i,true) * g (W.next i,false) = l i ∧
      g (i,true) * f (W.next i,false) = l i)
    (c : W.cut.Class) (closed : (W.record c).Closed) :
    ∃ col : I × Bool → Bool, (∀ d, col (W.move d) = !col d) ∧
      (∀ d, col (W.across d) = !col d) ∧
      (∏ i ∈ univ.filter (fun i => W.cut.cls (i,true) = c), l i) =
        ∏ d, if col d ∧ W.cut.cls d = c then f d * g (W.move d) else 1 := by
  obtain ⟨col,a,b⟩ := alternating_coloring W.move W.across W.move_inv W.across_inv
    W.move_ne W.across_ne
  let z := fun d => if W.cut.cls d = c then (if col d then f d else g d) else 1
  refine ⟨col,a,b,Eq.trans (b := ∏ d, z d) ?_ ?_⟩
  · rw [prod_filter,W.port_product]
    apply prod_congr rfl
    intro i _
    by_cases h : W.gap i
    · have t (e : Bool) : W.cut.cls (W.port i e) ≠ c := by
        intro m
        exact (W.is_closed _).mp closed _ m (by rw [Track.join_port,if_pos h])
      have t₁ : W.cut.cls (i,true) ≠ c := t true
      have t₂ : W.cut.cls (W.next i,false) ≠ c := t false
      simp [z,t₁,t₂]
    have s := W.class_step h
    have col' : col (W.next i,false) = !col (i,true) := by
      simpa only [Track.across_port] using b (W.port i true)
    by_cases t : W.cut.cls (i,true) = c
    · cases e : col (i,true) <;> simp [z,s,t,col',e,(link _ h).1,(link _ h).2]
    simp [z,s,t]
  rw [paired_product _ W.move_inv col a]
  apply prod_congr rfl
  intro d _
  have eq : W.cut.cls (W.move d) = W.cut.cls d := W.cut.cls_move _
  cases e : col d <;> by_cases t : W.cut.cls d = c <;> simp [z,eq,e,a,t]

variable {F : Type*} [Field F] {u : F} (w : I × Bool → Bool → F)
    (h0 : ∀ d b, w d b ≠ 0) (ne : u ≠ 0)
    (pair : ∀ d b, ∃ n : ℤ, w d b = u^n * w (W.move d) (!b))
    (link : ∀ i b, ¬W.gap i →
      w (W.next i,false) (!b) = (if W.mark i then -1 else 1) * w (i,true) b)

include h0 ne pair link

/-- A closed walk with j straight marks gives the rotation (-1)^j.
Each orientation state is transported to its opposite on crossing
a pair and on switching banks. The two products see the very same
set of ports. -/
theorem cycle_power (c : W.cut.Class) (closed : (W.record c).Closed) :
    ∃ n : ℤ, (-1 : F)^(W.record c).marks = u^n := by
  let l := fun i => if W.mark i then (-1:F) else 1
  have localProd (i) (h : ¬W.gap i) :
      w (i,true) true * (w (W.next i,false) false)⁻¹ = l i ∧
      (w (i,true) false)⁻¹ * w (W.next i,false) true = l i := by
    have t := link i true h
    have v := link i false h
    simp only [Bool.not_false,Bool.not_true] at t v
    by_cases m : W.mark i <;> simp [l,t,v,m,h0]
  obtain ⟨col,_,_,eq⟩ := W.circuit_product (fun d => w d true)
    (fun d => (w d false)⁻¹) l localProd c closed
  have mark : (-1:F)^(W.record c).marks =
      ∏ i ∈ univ.filter (fun i => W.cut.cls (i,true) = c), l i := by
    rw [record,fibre,← prod_pow_eq_pow_sum]
    exact prod_congr (by ext; simp) fun i _ => (show (-1:F)^(if W.mark i then (1:ℕ) else 0) = l i by
      by_cases h : W.mark i <;> simp [h,l])
  rw [mark,eq]
  apply power_product ne
  intro d
  split
  · obtain ⟨n,h⟩ := pair d true
    exact ⟨n,by rw [h,Bool.not_true,mul_assoc,mul_inv_cancel₀ (h0 _ _),mul_one]⟩
  exact ⟨0,(zpow_zero _).symm⟩

theorem half_turn (odd : 0 < W.oddCycles) : ∃ n : ℤ, (-1 : F) = u^n := by
  have no := mt W.odd_cycles_zero.mpr (ne_of_gt odd)
  unfold EvenCycles at no
  push_neg at no
  obtain ⟨c,closed,o⟩ := no
  rw [WalkData.odd,if_neg (fun h => h.1.ne' closed.1)] at o
  have j : Odd (W.record c).marks := Nat.odd_iff.mpr (by omega)
  rw [← j.neg_one_pow]
  exact W.cycle_power w h0 ne pair link c closed

end Wiring

end
end PolygonDissection.Research.RowGraph
