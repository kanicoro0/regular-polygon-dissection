import PolygonDissection.LeafSupportRank

/-! A single C/I core on a tree component: two distinct leaf vertices
are forced by its edge support. C and I act on the original slots;
the support graph is merely their image, not a new traversal. -/
namespace PolygonDissection.LeafTreeCore
open Set LeafPairTransport LeafTreeSupport LeafSupportRank
noncomputable section

variable {V E D : Type*} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E]
variable (u v : E → V) (vertex : D → V) (edge : D → E)
variable (C I : D → D) (r : D)

abbrev Core := {d : D // Reach C I r d}

def coreC (d : Core C I r) : Core C I r :=
  ⟨C d.val,d.property.tail (Or.inl rfl)⟩
def coreI (d : Core C I r) : Core C I r :=
  ⟨I d.val,d.property.tail (Or.inr rfl)⟩

def support : Finset E := by
  classical
  exact (Finset.univ : Finset E).filter (fun e => ∃ d : D, Reach C I r d ∧ edge d = e)

theorem support_mem (d : Core C I r) : edge d.val ∈ support edge C I r := by
  classical
  unfold support
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.val,d.property,rfl⟩

theorem support_occurs (e : SE (support edge C I r)) :
    ∃ d : Core C I r, edge d.val = e.val := by
  classical
  have h := e.property
  unfold support at h
  obtain ⟨d,hr,hd⟩ := (Finset.mem_filter.mp h).2
  exact ⟨⟨d,hr⟩,hd⟩

variable (hCedge : ∀ d, edge (C d) = edge d)
variable (hCends : ∀ d,
  (vertex d = u (edge d) ∧ vertex (C d) = v (edge d)) ∨
  (vertex d = v (edge d) ∧ vertex (C d) = u (edge d)))
variable (hIvertex : ∀ d, vertex (I d) = vertex d)
variable (hIdiff : ∀ d, I d ≠ d → edge (I d) ≠ edge d)

def supportEdge (d : Core C I r) : SE (support edge C I r) :=
  ⟨edge d.val,support_mem edge C I r d⟩

def supportVertex (d : Core C I r) : SV u v (support edge C I r) := by
  refine ⟨vertex d.val,?_⟩
  rcases hCends d.val with h | h
  · rw [h.1]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨edge d.val,support_mem edge C I r d,rfl⟩)
  · rw [h.1]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨edge d.val,support_mem edge C I r d,rfl⟩)

theorem supportVertex_surjective :
    Function.Surjective (supportVertex u v vertex edge C I r hCends) := by
  intro z
  have hz := z.property
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨e,he,hz⟩ := Finset.mem_image.mp hz
    obtain ⟨d,hd⟩ := support_occurs edge C I r ⟨e,he⟩
    rcases hCends d.val with h | h
    · exact ⟨d,Subtype.ext (h.1.trans ((congrArg u hd).trans hz))⟩
    · exact ⟨coreC C I r d,Subtype.ext (h.2.trans ((congrArg u hd).trans hz))⟩
  · obtain ⟨e,he,hz⟩ := Finset.mem_image.mp hz
    obtain ⟨d,hd⟩ := support_occurs edge C I r ⟨e,he⟩
    rcases hCends d.val with h | h
    · exact ⟨coreC C I r d,Subtype.ext (h.2.trans ((congrArg v hd).trans hz))⟩
    · exact ⟨d,Subtype.ext (h.1.trans ((congrArg v hd).trans hz))⟩

include hCends hIvertex hIdiff in
/-- Under ambient tree rank, the original reachable slots include
two fixed I-slots at distinct vertices. No assumptions on the
connectedness or shape of the support are used. -/
theorem core_two_leaves
    (hconn : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) (vertex r) x)
    (htree : Fintype.card E + 1 = Fintype.card V) :
    ∃ a b : D, Reach C I r a ∧ Reach C I r b ∧
      I a = a ∧ I b = b ∧ vertex a ≠ vertex b := by
  let S := support edge C I r
  let vr := supportVertex u v vertex edge C I r hCends
  let er := supportEdge edge C I r
  let z := vr ⟨r,Relation.ReflTransGen.refl⟩
  have hconn' : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) z.val x := hconn
  have hcount := support_count u v S z (ambient_tree_injective u v z.val hconn' htree)
  have hIv : ∀ d, vr (coreI C I r d) = vr d :=
    fun d => Subtype.ext (hIvertex d.val)
  have hIe : ∀ d, coreI C I r d ≠ d → er (coreI C I r d) ≠ er d := by
    intro d hn he
    apply hIdiff d.val (fun h => hn (Subtype.ext h))
    exact congrArg Subtype.val he
  have hslot : ∀ d, incident (src u v S) (dst u v S) (vr d) (er d) := by
    intro d
    rcases hCends d.val with h | h
    · exact Or.inl (Subtype.ext h.1.symm)
    · exact Or.inr (Subtype.ext h.1.symm)
  obtain ⟨a,b,ha,hb,hab⟩ := two_leaves_distinct_vertices
    (src u v S) (dst u v S) vr er (coreI C I r)
    hIv hIe hslot (Fintype.card_pos_iff.mpr ⟨z⟩)
    hcount (incident_support u v S) (supportVertex_surjective u v vertex edge C I r hCends)
  exact ⟨a.val,b.val,a.property,b.property,congrArg Subtype.val ha,
    congrArg Subtype.val hb,fun h => hab (Subtype.ext h)⟩

include hCends hIvertex hIdiff in
/-- Both standard uses: no leafless core in a tree; any two distinct
reachable leaf slots have different vertex labels. The latter uses
the previously verified unique-other theorem, not an ordered path. -/
theorem tree_leaf_pair_distinct
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ d, C d ≠ d)
    (hconn : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) (vertex r) x)
    (htree : Fintype.card E + 1 = Fintype.card V)
    (a b : Leaf I) (ha : Reach C I r a.val) (hb : Reach C I r b.val)
    (hne : a ≠ b) : vertex a.val ≠ vertex b.val := by
  obtain ⟨x,y,hx,hy,hIx,hIy,hxy⟩ :=
    core_two_leaves u v vertex edge C I r hCends hIvertex hIdiff hconn htree
  let xx : Leaf I := ⟨x,hIx⟩
  let yy : Leaf I := ⟨y,hIy⟩
  have hU := LeafComponentCount.uniqueOther_of_involutions C I hC hI hfree
  have hab : Reach C I a.val b.val :=
    (reach_symmetric C I hC hI ha).trans hb
  have H (z : Leaf I) (hz : Reach C I r z.val) : z = a ∨ z = b := by
    by_cases he : z = a
    · exact Or.inl he
    · exact Or.inr ((partner_eq C I hU a z he
        ((reach_symmetric C I hC hI ha).trans hz)).symm.trans
        (partner_eq C I hU a b hne.symm hab))
  rcases H xx hx with hx' | hx' <;> rcases H yy hy with hy' | hy'
  · exact False.elim (hxy (congrArg (fun z : Leaf I => vertex z.val) (hx'.trans hy'.symm)))
  · intro h
    apply hxy
    exact (congrArg (fun z : Leaf I => vertex z.val) hx').trans
      (h.trans (congrArg (fun z : Leaf I => vertex z.val) hy').symm)
  · intro h
    apply hxy
    exact (congrArg (fun z : Leaf I => vertex z.val) hx').trans
      (h.symm.trans (congrArg (fun z : Leaf I => vertex z.val) hy').symm)
  · exact False.elim (hxy (congrArg (fun z : Leaf I => vertex z.val) (hx'.trans hy'.symm)))

end
end PolygonDissection.LeafTreeCore
