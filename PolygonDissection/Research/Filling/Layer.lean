import PolygonDissection.Research.Filling.Partition

/-! # A proper filled piece with holes in a dissection of size at most three -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

variable {n : ℕ} {P : Fin n → Set Plane} {i j k : Fin n}

theorem Envelope.inner_or_outer (e : Envelope A F) (reg : core V = V)
    (conn : IsConnected (interior V)) (avoid : Disjoint (interior V) A) :
    V ⊆ F ∨ Disjoint V (interior F) := by
  rw [← reg]
  rcases e.side conn.2 avoid with h|h
  · exact .inl (closure_minimal (h.trans interior_subset) e.compact.isClosed)
  exact .inr ((disjoint_compl_left.mono h interior_subset).closure_left isOpen_interior)

theorem Envelope.away (e : Envelope A F) (z : x ∈ F) (miss : x ∉ A) :
    x ∈ interior F :=
  Classical.byContradiction fun h => miss (e.boundary ⟨subset_closure z,h⟩)

/-- A proper filled piece with holes has one inner piece and one
outer piece. The inner piece is intrinsically recoverable. -/
structure Layer (H : Set Plane) (P : Fin n → Set Plane) (F : Set Plane)
    (i j k : Fin n) : Prop where
  distinct : j ≠ i ∧ k ≠ i ∧ j ≠ k
  all : ∀ l, l = i ∨ l = j ∨ l = k
  inner : P j = closure (F \ P i)
  outer : Disjoint (interior F) (P k)
  cover : F ∪ P k = H

namespace Partition
variable (d : Partition H P)
include d

theorem layer (h : n ≤ 3) (e : Envelope (P i) F) (hole : F ≠ P i) (proper : F ≠ H) :
    ∃ j k, Layer H P F i j k := by
  have sub := d.contained e
  obtain ⟨x,hx,miss⟩ := Set.not_subset.mp (show ¬ F ⊆ P i from
    fun h => hole (h.antisymm e.subset))
  obtain ⟨j,hj⟩ := mem_iUnion.mp (d.cover.symm.subset (sub hx))
  have ji : j ≠ i := by rintro rfl; exact miss hj
  have js : P j ⊆ F :=
    (e.inner_or_outer (d.reg j) (d.conn j) (d.dis ji)).resolve_right fun a =>
      Set.disjoint_left.mp a hj (e.away hx miss)
  obtain ⟨y,hy,off⟩ := Set.not_subset.mp (show ¬ H ⊆ F from
    fun h => proper (sub.antisymm h))
  obtain ⟨k,hk⟩ := mem_iUnion.mp (d.cover.symm.subset hy)
  have ki : k ≠ i := by rintro rfl; exact off (e.subset hk)
  have jk : j ≠ k := by rintro rfl; exact off (js hk)
  have sep := ((e.inner_or_outer (d.reg k) (d.conn k) (d.dis ki)).resolve_left
    fun a => off (a hk)).symm
  have all (l : Fin n) : l = i ∨ l = j ∨ l = k := by
    have t : ({i,j,k} : Finset (Fin n)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa [Ne.symm ji, Ne.symm ki, jk] using h)
    simpa using (show l ∈ ({i,j,k} : Finset (Fin n)) by rw [t];simp)
  refine ⟨j,k,⟨ji,ki,jk⟩,all,Subset.antisymm ?_ ?_,sep,
    Subset.antisymm (union_subset sub (d.sub k)) ?_⟩
  · exact (d.reg j).symm.subset.trans (closure_mono
      fun _ a => ⟨js (interior_subset a),Set.disjoint_left.mp (d.dis ji) a⟩)
  · apply closure_minimal _ (d.piece j).isClosed
    rintro z ⟨m,w⟩
    obtain ⟨l,a⟩ := mem_iUnion.mp (d.cover.symm.subset (sub m))
    rcases all l with rfl|rfl|rfl
    · exact (w a).elim
    · exact a
    exact (Set.disjoint_left.mp sep (e.away m w) a).elim
  intro z m
  obtain ⟨l,a⟩ := mem_iUnion.mp (d.cover.symm.subset m)
  rcases all l with rfl|rfl|rfl
  · exact .inl (e.subset a)
  · exact .inl (js a)
  exact .inr a

/-- The outer piece cannot itself have a hole unless it encloses
the whole host. A nested pair of proper holes would need more pieces. -/
theorem simple_outer (e : Envelope (P i) F) (lay : Layer H P F i j k)
    (proper : ∀ V, Envelope (P k) V → V ≠ H) : SimplePolygon (P k) := by
  obtain ⟨V,a⟩ := d.fills k
  have ins := e.connected (d.reg i) (d.conn i)
    (e.polygonal (d.reg i) (of_boundary (d.poly i)))
  rcases a.inner_or_outer (e.regular (d.reg i)) ins lay.outer with sub|sep
  · exact (proper V a ((d.contained a).antisymm <|
      lay.cover.symm.subset.trans (union_subset sub a.subset))).elim
  have t : V = P k := by
    apply Subset.antisymm _ a.subset
    intro x m
    by_contra miss
    have v := lay.cover.symm.subset (d.contained a m)
    exact Set.disjoint_left.mp sep (v.resolve_right miss) (a.away m miss)
  exact t ▸ d.simple a

end Partition

end
end PolygonDissection.Research.Filling
