import PolygonDissection.ReducedIncidence
import PolygonDissection.LeafPairTransport

/-! Restrict the finite actual angle graph to one component.
No numbering of components and no canonical choice of a root is needed.
The edge type keeps parallel occurrences distinct. -/
namespace PolygonDissection.LeafVDComponent
open ReducedIncidence LeafPairTransport
noncomputable section

variable {V E D : Type*}
variable (u v : E → V) (root : V)

abbrev Connected (x : V) := Relation.ReflTransGen (Adj u v) root x
abbrev CV := {x : V // Connected u v root x}
abbrev CE := {e : E // Connected u v root (u e)}

theorem adj_symm : Symmetric (Adj u v) := by
  rintro x y ⟨e,h|h⟩
  · exact ⟨e,Or.inr ⟨h.1,h.2⟩⟩
  · exact ⟨e,Or.inl ⟨h.1,h.2⟩⟩

theorem edge_connected_iff (e : E) :
    Connected u v root (u e) ↔ Connected u v root (v e) := by
  exact ⟨fun h => h.tail ⟨e,Or.inl ⟨rfl,rfl⟩⟩,
    fun h => h.tail ⟨e,Or.inr ⟨rfl,rfl⟩⟩⟩

def src (e : CE u v root) : CV u v root := ⟨u e.val,e.property⟩
def dst (e : CE u v root) : CV u v root :=
  ⟨v e.val,(edge_connected_iff u v root e.val).mp e.property⟩
def base : CV u v root := ⟨root,Relation.ReflTransGen.refl⟩

theorem adj_restrict {x y : CV u v root} (h : Adj u v x.val y.val) :
    Adj (src u v root) (dst u v root) x y := by
  obtain ⟨e,he|he⟩ := h
  · have hu : Connected u v root (u e) := he.1.symm ▸ x.property
    exact ⟨⟨e,hu⟩,Or.inl ⟨Subtype.ext he.1,Subtype.ext he.2⟩⟩
  · have hu : Connected u v root (u e) := he.1.symm ▸ y.property
    exact ⟨⟨e,hu⟩,Or.inr ⟨Subtype.ext he.1,Subtype.ext he.2⟩⟩

theorem connected (x : CV u v root) :
    Relation.ReflTransGen (Adj (src u v root) (dst u v root)) (base u v root) x := by
  rcases x with ⟨x,hx⟩
  induction hx with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    exact ih.tail (adj_restrict u v root (x := ⟨b,hb⟩) (y := ⟨c,hb.tail hbc⟩) hbc)

section Slots
variable (vertex : D → V) (edge : D → E) (C I : D → D)
variable (hCends : ∀ d,
  (vertex d = u (edge d) ∧ vertex (C d) = v (edge d)) ∨
  (vertex d = v (edge d) ∧ vertex (C d) = u (edge d)))
variable (hIvertex : ∀ d, vertex (I d) = vertex d)

include hCends in
theorem C_adj (d : D) : Adj u v (vertex d) (vertex (C d)) := by
  rcases hCends d with h|h
  · exact ⟨edge d,Or.inl ⟨h.1.symm,h.2.symm⟩⟩
  · exact ⟨edge d,Or.inr ⟨h.2.symm,h.1.symm⟩⟩

end Slots

def rank : ℕ :=
  Nat.card (CE u v root) + 1 - Nat.card (CV u v root)

theorem rank_zero_iff [Finite V] [Finite E]
    [Fintype (CV u v root)] [Fintype (CE u v root)] :
    rank u v root = 0 ↔
      Fintype.card (CE u v root) + 1 = Fintype.card (CV u v root) := by
  classical
  unfold rank
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  have h := connected_edge_lower_bound (K := ℚ) (base u v root)
    (src u v root) (dst u v root) (connected u v root)
  omega

/-- The component is independent of the chosen starting vertex. Use
equality of the two actual subtypes, not canonical graph numbering. -/
theorem connected_iff_of_reach {s : V}
    (h : Connected u v root s) (x : V) :
    Connected u v root x ↔ Connected u v s x :=
  ⟨fun hx => (Relation.ReflTransGen.symmetric (adj_symm u v) h).trans hx,
    fun hx => h.trans hx⟩

theorem rank_invariant {s : V} (h : Connected u v root s) :
    rank u v root = rank u v s := by
  have hv : (fun x => Connected u v root x) =
      (fun x => Connected u v s x) :=
    funext (fun x => propext (connected_iff_of_reach u v root h x))
  have he : (fun e : E => Connected u v root (u e)) =
      (fun e : E => Connected u v s (u e)) :=
    funext (fun e => propext (connected_iff_of_reach u v root h (u e)))
  unfold rank CV CE
  rw [hv,he]

end
end PolygonDissection.LeafVDComponent
