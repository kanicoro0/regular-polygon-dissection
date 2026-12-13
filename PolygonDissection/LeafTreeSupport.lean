import PolygonDissection.LeafComponentCount

/-! A finite support with at most |V|-1 edges and no isolated vertices
has two distinct degree-one vertices. A slot component supported on
such a graph must have a leaf at each of them. No walk order is used. -/
namespace PolygonDissection.LeafTreeSupport
open scoped BigOperators
open LeafPairTransport
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (u v : E → V)

def degree (x : V) : ℕ := by
  classical
  exact ∑ e, ((if u e = x then 1 else 0) + (if v e = x then 1 else 0))

theorem degree_sum :
    ∑ x, degree u v x = 2 * Fintype.card E := by
  classical
  unfold degree
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  have h₁ (e : E) : (∑ x : V, if u e = x then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (u e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have h₂ (e : E) : (∑ x : V, if v e = x then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (v e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp [h₁,h₂,two_mul,Nat.mul_comm]

def incident (x : V) (e : E) : Prop := u e = x ∨ v e = x

theorem degree_pos {x : V} {e : E} (h : incident u v x e) :
    0 < degree u v x := by
  classical
  unfold degree
  have hle := Finset.single_le_sum
    (f := fun e : E => (if u e = x then (1 : ℕ) else 0) +
      (if v e = x then 1 else 0))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  rcases h with h | h
  · simp [h] at hle
    omega
  · simp [h] at hle
    omega

theorem degree_one_unique {x : V} {e e' : E}
    (hdeg : degree u v x = 1)
    (h : incident u v x e) (h' : incident u v x e') : e = e' := by
  classical
  by_contra hne
  let w : E → ℕ := fun j =>
    (if u j = x then 1 else 0) + (if v j = x then 1 else 0)
  have hpos : 1 ≤ w e := by
    rcases h with h | h <;> simp [w,h]
  have hpos' : 1 ≤ w e' := by
    rcases h' with h | h <;> simp [w,h]
  have hle : (∑ j ∈ ({e,e'} : Finset E), w j) ≤ ∑ j, w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro i _ _
      exact Nat.zero_le _)
  have hs : (∑ j ∈ ({e,e'} : Finset E), w j) = w e + w e' := by
    simp [hne]
  change (∑ j, w j) = 1 at hdeg
  omega

/-- The support need not be connected. The edge-count inequality is
supplied by the ambient tree's incidence kernel, not by enumeration. -/
theorem two_degree_one (hn : 0 < Fintype.card V)
    (hcount : Fintype.card E + 1 ≤ Fintype.card V)
    (hincident : ∀ x, ∃ e, incident u v x e) :
    ∃ x y : V, x ≠ y ∧ degree u v x = 1 ∧ degree u v y = 1 := by
  classical
  let S := Finset.univ.filter (fun x : V => degree u v x = 1)
  have hpos (x : V) : 0 < degree u v x := by
    obtain ⟨e,he⟩ := hincident x
    exact degree_pos u v he
  have hpoint (x : V) : 2 ≤ degree u v x + (if x ∈ S then 1 else 0) := by
    by_cases h : degree u v x = 1
    · simp [S,h]
    · have hp := hpos x
      simp [S,h]
      omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib,degree_sum] at hsum
  have hs : (∑ x : V, if x ∈ S then (1 : ℕ) else 0) = S.card := by
    rw [← Finset.sum_filter]
    simp
  rw [hs] at hsum
  have hconst : (∑ _x : V, (2 : ℕ)) = 2 * Fintype.card V := by simp [Nat.mul_comm]
  rw [hconst] at hsum
  have hcard : 1 < S.card := by omega
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨x,y,hne,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩

section Slots
variable {D : Type*} (vertex : D → V) (edge : D → E) (I : D → D)
variable (hIvertex : ∀ d, vertex (I d) = vertex d)
variable (hIdiff : ∀ d, I d ≠ d → edge (I d) ≠ edge d)
variable (hslot : ∀ d, incident u v (vertex d) (edge d))

include hIvertex hIdiff hslot in
/-- A degree-one vertex in the core support admits only fixed I-slots. -/
theorem leaf_of_degree_one (d : D)
    (h : degree u v (vertex d) = 1) : I d = d := by
  by_contra hn
  apply hIdiff d hn
  apply degree_one_unique u v h
  · rw [← hIvertex d]
    exact hslot (I d)
  · exact hslot d

include hIvertex hIdiff hslot in
/-- Use the slot type of one actual C/I orbit as D. All support
vertices have a slot because C crosses to the opposite half-edge.
This theorem supplies two leaves at distinct geometric vertices;
the verified component count already bounds the total by two. -/
theorem two_leaves_distinct_vertices
    (hn : 0 < Fintype.card V)
    (hcount : Fintype.card E + 1 ≤ Fintype.card V)
    (hincident : ∀ x, ∃ e, incident u v x e)
    (hsurj : Function.Surjective vertex) :
    ∃ a b : D, I a = a ∧ I b = b ∧ vertex a ≠ vertex b := by
  obtain ⟨x,y,hxy,hx,hy⟩ := two_degree_one u v hn hcount hincident
  obtain ⟨a,ha⟩ := hsurj x
  obtain ⟨b,hb⟩ := hsurj y
  refine ⟨a,b,leaf_of_degree_one u v vertex edge I hIvertex hIdiff hslot a
    (ha.symm ▸ hx),leaf_of_degree_one u v vertex edge I hIvertex hIdiff hslot b
    (hb.symm ▸ hy),?_⟩
  rw [ha,hb]
  exact hxy

end Slots
end
end PolygonDissection.LeafTreeSupport
