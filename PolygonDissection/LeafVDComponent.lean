import PolygonDissection.LeafVDComponentBase
import PolygonDissection.LeafTreeCore

/-! Tree-support extension of the common component restriction.
The graph, rank and component reachability are defined once in
LeafVDComponentBase and imported by both branches. -/
namespace PolygonDissection.LeafVDComponent
open ReducedIncidence LeafPairTransport
noncomputable section

variable {V E D : Type*}
variable (u v : E → V) (root : V)

section Slots
variable (vertex : D → V) (edge : D → E) (C I : D → D)
variable (hCends : ∀ d,
  (vertex d = u (edge d) ∧ vertex (C d) = v (edge d)) ∨
  (vertex d = v (edge d) ∧ vertex (C d) = u (edge d)))
variable (hIvertex : ∀ d, vertex (I d) = vertex d)
variable (hIdiff : ∀ d, I d ≠ d → edge (I d) ≠ edge d)

abbrev CD := {d : D // Connected u v root (vertex d)}


def slotVertex (d : CD u v root vertex) : CV u v root :=
  ⟨vertex d.val,d.property⟩
def slotEdge (d : CD u v root vertex) : CE u v root := by
  refine ⟨edge d.val,?_⟩
  rcases hCends d.val with h|h
  · exact h.1 ▸ d.property
  · exact (edge_connected_iff u v root _).mpr (h.1 ▸ d.property)
def slotC (d : CD u v root vertex) : CD u v root vertex :=
  ⟨C d.val,d.property.tail (C_adj u v vertex edge C hCends d.val)⟩
def slotI (d : CD u v root vertex) : CD u v root vertex :=
  ⟨I d.val,(hIvertex d.val).symm ▸ d.property⟩

theorem slotC_ends (d : CD u v root vertex) :
    (slotVertex u v root vertex d =
        src u v root (slotEdge u v root vertex edge C hCends d) ∧
      slotVertex u v root vertex (slotC u v root vertex edge C hCends d) =
        dst u v root (slotEdge u v root vertex edge C hCends d)) ∨
    (slotVertex u v root vertex d =
        dst u v root (slotEdge u v root vertex edge C hCends d) ∧
      slotVertex u v root vertex (slotC u v root vertex edge C hCends d) =
        src u v root (slotEdge u v root vertex edge C hCends d)) := by
  rcases hCends d.val with h|h
  · exact Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩
  · exact Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩

theorem slotI_vertex (d : CD u v root vertex) :
    slotVertex u v root vertex (slotI u v root vertex I hIvertex d) =
      slotVertex u v root vertex d :=
  Subtype.ext (hIvertex d.val)

include hIdiff in
theorem slotI_edge_ne (d : CD u v root vertex)
    (hn : slotI u v root vertex I hIvertex d ≠ d) :
    slotEdge u v root vertex edge C hCends (slotI u v root vertex I hIvertex d) ≠
      slotEdge u v root vertex edge C hCends d := by
  intro he
  exact hIdiff d.val (fun h => hn (Subtype.ext h)) (congrArg Subtype.val he)

include hCends hIvertex in
theorem slot_reach_mem {a b : D} (ha : Connected u v root (vertex a))
    (h : Reach C I a b) : Connected u v root (vertex b) := by
  induction h with
  | refl => exact ha
  | @tail b c _ hbc ih =>
    rcases hbc with h|h
    · rw [h]
      exact ih.tail (C_adj u v vertex edge C hCends b)
    · rw [h,hIvertex]
      exact ih

include hCends hIvertex in
theorem reach_restrict {a b : D} (ha : Connected u v root (vertex a))
    (h : Reach C I a b) :
    Reach (slotC u v root vertex edge C hCends)
      (slotI u v root vertex I hIvertex)
      ⟨a,ha⟩ ⟨b,slot_reach_mem u v root vertex edge C I hCends hIvertex ha h⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    apply ih.tail
    rcases hbc with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

include hCends hIvertex hIdiff in
theorem tree_pair_distinct [Finite V] [Finite E] [Finite D]
    [Fintype (CV u v root)] [Fintype (CE u v root)]
    (htree : Fintype.card (CE u v root) + 1 = Fintype.card (CV u v root))
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ d, C d ≠ d)
    (a b : Leaf I) (ha : Connected u v root (vertex a.val))
    (hab : Reach C I a.val b.val) (hne : a ≠ b) :
    vertex a.val ≠ vertex b.val := by
  classical
  letI : Fintype (CD u v root vertex) := Fintype.ofFinite _
  let C' := slotC u v root vertex edge C hCends
  let I' := slotI u v root vertex I hIvertex
  let a' : Leaf I' := ⟨⟨a.val,ha⟩,Subtype.ext a.property⟩
  let b' : Leaf I' := ⟨⟨b.val,slot_reach_mem u v root vertex edge C I hCends hIvertex ha hab⟩,
    Subtype.ext b.property⟩
  have hc' : Function.Involutive C' := fun d => Subtype.ext (hC d.val)
  have hi' : Function.Involutive I' := fun d => Subtype.ext (hI d.val)
  have hf' : ∀ d, C' d ≠ d := fun d h => hfree d.val (congrArg Subtype.val h)
  have hn' : a' ≠ b' := fun h => hne (Subtype.ext (congrArg (fun z : Leaf I' => z.val.val) h))
  have hcroot : ∀ z, Relation.ReflTransGen (Adj (src u v root) (dst u v root))
      (slotVertex u v root vertex a'.val) z := by
    intro z
    exact (Relation.ReflTransGen.symmetric (adj_symm _ _) (connected u v root
      (slotVertex u v root vertex a'.val))).trans (connected u v root z)
  have h := LeafTreeCore.tree_leaf_pair_distinct
    (src u v root) (dst u v root) (slotVertex u v root vertex)
    (slotEdge u v root vertex edge C hCends) C' I' a'.val
    (slotC_ends u v root vertex edge C hCends)
    (slotI_vertex u v root vertex I hIvertex)
    (slotI_edge_ne u v root vertex edge C I hCends hIvertex hIdiff)
    hc' hi' hf' hcroot htree a' b' Relation.ReflTransGen.refl
    (reach_restrict u v root vertex edge C I hCends hIvertex ha hab) hn'
  exact fun he => h (Subtype.ext he)

include hCends hIvertex hIdiff in
theorem tree_core_has_leaf [Finite V] [Finite E] [Finite D]
    [Fintype (CV u v root)] [Fintype (CE u v root)]
    (htree : Fintype.card (CE u v root) + 1 = Fintype.card (CV u v root))
    (a : D) (ha : Connected u v root (vertex a)) :
    ∃ b : D, Reach C I a b ∧ I b = b := by
  classical
  letI : Fintype (CD u v root vertex) := Fintype.ofFinite _
  let C' := slotC u v root vertex edge C hCends
  let I' := slotI u v root vertex I hIvertex
  let a' : CD u v root vertex := ⟨a,ha⟩
  have hcroot : ∀ z, Relation.ReflTransGen (Adj (src u v root) (dst u v root))
      (slotVertex u v root vertex a') z := by
    intro z
    exact (Relation.ReflTransGen.symmetric (adj_symm _ _) (connected u v root
      (slotVertex u v root vertex a'))).trans (connected u v root z)
  obtain ⟨b,c,hb,hc,hIb,hIc,hne⟩ := LeafTreeCore.core_two_leaves
    (src u v root) (dst u v root) (slotVertex u v root vertex)
    (slotEdge u v root vertex edge C hCends) C' I' a'
    (slotC_ends u v root vertex edge C hCends)
    (slotI_vertex u v root vertex I hIvertex)
    (slotI_edge_ne u v root vertex edge C I hCends hIvertex hIdiff)
    hcroot htree
  refine ⟨b.val,?_,congrArg Subtype.val hIb⟩
  exact map_reach C I C' I' Subtype.val (fun _ => rfl) (fun _ => rfl) hb

end Slots

end
end PolygonDissection.LeafVDComponent
