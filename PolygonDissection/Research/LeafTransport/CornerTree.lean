import PolygonDissection.LeafVDComponentBase
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum

/-! # Nonbacktracking walks in a subdivided corner multigraph

An edge occurrence becomes a vertex, so a walk remembers the owner even
when another edge has precisely the same two ends. -/
namespace PolygonDissection.Research.LeafTransport
open SimpleGraph
namespace CornerTree

variable {V E : Type*} (u v : E → V)

/-- Incidence subdivision, retaining both the original vertices and the edge identities. -/
def subdivision : SimpleGraph (V ⊕ E) where
  Adj
    | .inl x, .inr e | .inr e, .inl x => x = u e ∨ x = v e
    | _, _ => False
  symm := by rintro (x|e) (y|f) h <;> exact h
  loopless := by rintro (x|e) <;> exact id

private def halfEdge (b : E × Bool) : (subdivision u v).edgeSet :=
  ⟨s(Sum.inl (if b.2 then v b.1 else u b.1), Sum.inr b.1), by
    change (_ = _ ∨ _ = _)
    cases b with | mk e dir => cases dir <;> simp⟩

private theorem halfEdge_surjective : Function.Surjective (halfEdge u v) := by
  rintro ⟨z,hz⟩
  induction z using Sym2.inductionOn with
  | _ x y =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact False.elim hz
      | inr e =>
        rcases hz with h|h <;> subst x
        · exact ⟨(e,false),rfl⟩
        · exact ⟨(e,true),rfl⟩
    | inr e =>
      cases y with
      | inr f => exact False.elim hz
      | inl x =>
        rcases hz with h|h <;> subst x
        · exact ⟨(e,false),Subtype.ext (Sym2.eq_swap)⟩
        · exact ⟨(e,true),Subtype.ext (Sym2.eq_swap)⟩

private theorem subdivision_connected (r : V)
    (hc : ∀ x, LeafVDComponent.Connected u v r x) : (subdivision u v).Connected := by
  let G := subdivision u v
  have liftReach (x : V) : G.Reachable (.inl r) (.inl x) := by
    induction hc x with
    | refl => exact .rfl
    | @tail a b _ hab ih =>
      obtain ⟨e,⟨heu,hev⟩|⟨heu,hev⟩⟩ := hab
      · exact ih.trans ((show G.Adj (.inl a) (.inr e) from Or.inl heu.symm).reachable.trans
          (show G.Adj (.inr e) (.inl b) from Or.inr hev.symm).reachable)
      · exact ih.trans ((show G.Adj (.inl a) (.inr e) from Or.inr hev.symm).reachable.trans
          (show G.Adj (.inr e) (.inl b) from Or.inl heu.symm).reachable)
  apply (connected_iff_exists_forall_reachable G).mpr
  refine ⟨.inl r, ?_⟩
  rintro (x|e)
  · exact liftReach x
  · exact (liftReach (u e)).trans
      (show G.Adj (.inl (u e)) (.inr e) from Or.inl rfl).reachable

/-- An upper bound by twice the number of occurrences suffices: connectedness
supplies the other inequality. No no-loop or no-parallel-edge premise is needed. -/
theorem isTree [Finite V] [Finite E] (r : V)
    (hc : ∀ x, LeafVDComponent.Connected u v r x)
    (ht : Nat.card E + 1 = Nat.card V) : (subdivision u v).IsTree := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  have hconn := subdivision_connected u v r hc
  have low := hconn.card_vert_le_card_edgeSet_add_one
  have high := Nat.card_le_card_of_surjective _ (halfEdge_surjective u v)
  rw [Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] at high
  rw [Nat.card_sum] at low
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  rw [Nat.card_sum]
  omega

variable {W : Type*} {G : SimpleGraph W}

/-- Each two consecutive steps have distinct outside vertices. The final
length constraint prevents the clamped indexing of `getVert` from counting a
fictitious step. -/
def Nonbacktracking {a b : W} (p : G.Walk a b) : Prop :=
  ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i+2)

/-- In a forest local non-reversal already forces a path, even for infinite forests. -/
theorem isPath_of_nonbacktracking (hg : G.IsAcyclic) {a b : W} (p : G.Walk a b)
    (hn : Nonbacktracking p) : p.IsPath := by
  classical
  induction p with
  | nil => exact .nil
  | @cons x y z h q ih =>
    have hq : q.IsPath := ih fun i hi => by
      simpa only [Walk.getVert_cons_succ, Nat.succ_add] using
        hn (i+1) (by rw [Walk.length_cons]; omega)
    apply (Walk.cons_isPath_iff h q).mpr
    refine ⟨hq, fun hx => ?_⟩
    let s := q.takeUntil x hx
    have he := hg.path_unique (⟨s,hq.takeUntil hx⟩ : G.Path y x) (.singleton h.symm)
    have hw : s = .cons h.symm .nil := congrArg Subtype.val he
    have ht := q.take_spec hx
    change s.append _ = q at ht
    rw [hw] at ht
    rw [← ht] at hn
    exact hn 0 (by simp [Walk.append]) (by simp [Walk.append])

/-- Two nonbacktracking blocks glue if the last incoming occurrence
and the first outgoing occurrence differ. In a subdivision these are the
neighbours on the two sides of the join, so parallel edges remain visible. -/
theorem nonbacktracking_append {a b c : W} (p : G.Walk a b) (q : G.Walk b c)
    (hp : Nonbacktracking p) (hq : Nonbacktracking q)
    (hj : 0 < p.length → 0 < q.length → p.getVert (p.length-1) ≠ q.getVert 1) :
    Nonbacktracking (p.append q) := by
  intro i hi
  rw [Walk.length_append] at hi
  simp only [Walk.getVert_append]
  by_cases left : i+2 < p.length
  · simpa only [if_pos left, if_pos (show i < p.length by omega)] using hp i (by omega)
  by_cases mid : i+2 = p.length
  · simp only [if_pos (show i < p.length by omega), if_neg left, mid, Nat.sub_self,
      Walk.getVert_zero]
    simpa only [ite_self, mid, Walk.getVert_length] using hp i (by omega)
  by_cases last : i < p.length
  · simp only [if_pos last, if_neg left, show i+2-p.length = 1 by omega]
    rw [show i = p.length-1 by omega]
    exact hj (by omega) (by omega)
  · simp only [if_neg last, if_neg left]
    rw [show i+2-p.length = i-p.length+2 by omega]
    exact hq _ (by omega)

/-- Rank zero in the existing component model determines every intermediate
vertex and edge occurrence of any nonbacktracking walk between two points. -/
theorem component_walk_unique [Finite V] [Finite E] (r : V)
    (ht : LeafVDComponent.rank u v r = 0)
    {a b : LeafVDComponent.CV u v r ⊕ LeafVDComponent.CE u v r}
    (p q : (subdivision (LeafVDComponent.src u v r) (LeafVDComponent.dst u v r)).Walk a b)
    (hp : Nonbacktracking p) (hq : Nonbacktracking q) : p = q := by
  classical
  letI := Fintype.ofFinite (LeafVDComponent.CV u v r)
  letI := Fintype.ofFinite (LeafVDComponent.CE u v r)
  have hc := (LeafVDComponent.rank_zero_iff u v r).mp ht
  have tree := isTree _ _ (LeafVDComponent.base u v r)
    (LeafVDComponent.connected u v r) (by simpa only [Nat.card_eq_fintype_card] using hc)
  exact congrArg Subtype.val (tree.IsAcyclic.path_unique
    ⟨p,isPath_of_nonbacktracking tree.IsAcyclic p hp⟩
    ⟨q,isPath_of_nonbacktracking tree.IsAcyclic q hq⟩)

end CornerTree
end PolygonDissection.Research.LeafTransport
