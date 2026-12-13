import PolygonDissection.Research.RowGraph.TreeDifferences
import PolygonDissection.Research.RowGraph.Banks

/-! # A tree cannot sustain a change of colour around its vertices

If the port colours at a site are nonconstant, there must be at
least two distinct incident edges whose ports differ there. Such
edges would form a subgraph of minimum degree two, contradicting
existence of a leaf. There is no restriction on the number of owners,
the valence, or the type of the colours.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


open LeafVDComponent

/-- A function on a cyclic list cannot change at just one place.
Only the cycle of the two sites is relevant. -/
theorem cyclic_constant {X B : Type*} [Finite X] (σ : Perm X) (f : X → B)
    {x y : X} (s : σ.SameCycle x y)
    (unique : ∀ i j, σ.SameCycle x i → σ.SameCycle x j →
      f i ≠ f (σ i) → f j ≠ f (σ j) → i = j) : f x = f y := by
  by_contra h
  obtain ⟨i,xi,a,b⟩ := cycle_exit s (fun t => f x = f t) rfl h
  obtain ⟨j,yj,c,d⟩ := cycle_exit s.symm (fun t => f x ≠ f t) h (by simp)
  have ij := unique i j xi (s.trans yj) (fun e => b (a.trans e)) (fun e =>
    d (fun q => c (q.trans e.symm)))
  exact c (ij ▸ a)

section Tree
variable {V E X B : Type*} [Finite V] [Finite E]
variable (u v : E → V) (site : X → V) (edge : X → E) (mate : X → X)
variable (onto : Function.Surjective edge)
variable (span : ∀ d, (site d = u (edge d) ∧ site (mate d) = v (edge d)) ∨
  (site d = v (edge d) ∧ site (mate d) = u (edge d)))
variable (band : ∀ d, edge (mate d) = edge d)
variable (distinct : ∀ e, u e ≠ v e)
variable (paint : X → B)
variable (same : ∀ d, paint (mate d) = paint d)

def SplitAt (site : X → V) (edge : X → E) (paint : X → B) (d : X) :=
  ∃ e, site e = site d ∧ edge e = edge d ∧ paint e ≠ paint d

omit [Finite V] [Finite E] in
include span band distinct same in
theorem split_mate {d : X} (s : SplitAt site edge paint d) : SplitAt site edge paint (mate d) := by
  obtain ⟨e,hs,he,ne⟩ := s
  refine ⟨mate e,?_,by rw [band,band,he],by rw [same,same]; exact ne⟩
  have se := span e
  rw [he,hs] at se
  rcases se with ⟨a,b⟩|⟨a,b⟩ <;> rcases span d with ⟨c,g⟩|⟨c,g⟩
  · exact b.trans g.symm
  · exact (distinct _ (a.symm.trans c)).elim
  · exact (distinct _ (c.symm.trans a)).elim
  exact b.trans g.symm

/-- The local condition only needs to be checked when every corner
other than one candidate has agreeing arms. -/
def FanRule (site : X → V) (edge : X → E) (paint : X → B) : Prop :=
  ∀ d, (∀ e, site e = site d → SplitAt site edge paint e → edge e = edge d) →
    ∀ e, site e = site d → paint e = paint d

include span band distinct same in
theorem tree_site (rule : FanRule site edge paint) {r : V} (tree : rank u v r = 0)
    (x : X) (hx : Connected u v r (site x)) :
    ∀ y, site y = site x → paint y = paint x := by
  have here (a) {z} (p : site a = z) : LeafTreeSupport.incident u v z (edge a) :=
    (span a).elim (fun t => .inl (t.1.symm.trans p)) (fun t => .inr (t.1.symm.trans p))
  apply rule x
  intro a h ha
  exfalso
  let bad (i : E) := ∃ d, SplitAt site edge paint d ∧ edge d = i
  obtain ⟨z,_,_,⟨d,hd,rfl⟩,inc,only⟩ := subtree_leaf u v (site x)
    ((rank_invariant u v r hx).symm.trans tree) bad ⟨edge a,⟨a,ha,rfl⟩,here a h⟩
  have off (b) (hb : SplitAt site edge paint b) (eq : site b = z) : False := by
    have fixed := only _ ⟨b,hb,rfl⟩ (here b eq)
    obtain ⟨e,he,_,ne⟩ := hb
    refine ne (rule b (fun f hf sf => ?_) e he)
    exact (only _ ⟨f,sf,rfl⟩ (here f (hf.trans eq))).trans fixed.symm
  have hd' := split_mate u v site edge mate span band distinct paint same hd
  rcases span d with t|t <;> rcases inc with k|k
  · exact off d hd (t.1.trans k)
  · exact off _ hd' (t.2.trans k)
  · exact off _ hd' (t.2.trans k)
  exact off d hd (t.1.trans k)

include onto span band distinct same in
theorem tree_constant (rule : FanRule site edge paint) {r : V} (tree : rank u v r = 0)
    {x y : X} (hx : Connected u v r (site x)) (hy : Connected u v r (site y)) :
    paint x = paint y := by
  have path := (connected_iff_of_reach u v r hx _).mp hy
  suffices ∀ z, Connected u v (site x) z → ∀ t, site t = z → paint x = paint t from
    this _ path _ rfl
  intro z p
  induction p with
  | refl => exact fun t e => (tree_site u v site edge mate span band distinct paint same
      rule tree x hx t e).symm
  | @tail a b pa ab ih =>
    have hb : Connected u v r b := (hx.trans pa).tail ab
    obtain ⟨e,dir⟩ := ab
    obtain ⟨d,rfl⟩ := onto e
    have cross : ∃ i j, site i = a ∧ site j = b ∧ paint i = paint j := by
      rcases span d with ⟨p,q⟩|⟨p,q⟩ <;> rcases dir with ⟨l,k⟩|⟨l,k⟩
      · exact ⟨d,_,p.trans l,q.trans k,(same d).symm⟩
      · exact ⟨_,d,q.trans k,p.trans l,same d⟩
      · exact ⟨_,d,q.trans l,p.trans k,same d⟩
      exact ⟨d,_,p.trans k,q.trans l,(same d).symm⟩
    obtain ⟨i,j,hi,hj,ij⟩ := cross
    intro t ht
    exact (ih i hi).trans (ij.trans (tree_site u v site edge mate span band distinct paint same
      rule tree t (ht.symm ▸ hb) j (hj.trans ht.symm)))
end Tree

end
end PolygonDissection.Research.RowGraph
