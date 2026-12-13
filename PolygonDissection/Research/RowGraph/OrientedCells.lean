import PolygonDissection.Research.RowGraph.PolygonDomains
import PolygonDissection.Research.RowGraph.EdgeContacts

/-! # Orient the actual subdivision using the common axes of the vertex links -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open CellOrientation Set DirectedCells CellIncidence CellEdgeGraph
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  {V : Finset Plane}
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)
  (hc : ∀ i, IsClosed (Q i)) (hr : ∀ i, closure (interior (Q i)) = Q i)
  (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))

/-- Refining any cyclic list of raw sides preserves transitivity:
the lexicographic key increases except at the last reset to zero. -/
theorem walk_cells {m : ℕ} {s : Fin m → Finset ℝ} (σ : Equiv.Perm (FaceCell s))
    (edge : ∀ d, startKey (σ d) = endKey d) (x y) :
    ∃ n : ℕ, (σ : FaceCell s → FaceCell s)^[n] x = y := by
  let key (d : FaceCell s) := toLex (startKey d)
  have wrap (d) (h : key (σ d) ≤ key d) :
      (startKey (σ d)).1.val = 0 ∧ (startKey (σ d)).2 = 0 := by
    unfold key at h
    rw [edge,endKey] at h ⊢
    split_ifs at h ⊢
    · have t : (ProblemStatement.next d.1).val = 0 := by
        have pos := d.1.isLt
        by_cases e : d.1.val + 1 < m
        · exact False.elim (not_lt_of_ge h (Prod.Lex.left _ _
            (show d.1 < ProblemStatement.next d.1 from
              Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (Nat.mod_eq_of_lt e).symm)))
        change (d.1.val + 1) % m = 0
        rw [show d.1.val + 1 = m by omega,Nat.mod_self]
      exact ⟨t,rfl⟩
    · exact False.elim (not_lt_of_ge h (Prod.Lex.right _ d.2.property.1))
  have one : ∀ a b, key (σ a) ≤ key a → key (σ b) ≤ key b → a = b := by
    intro a b u v
    exact σ.injective (startKey_injective s (Prod.ext
      (Fin.ext ((wrap a u).1.trans (wrap b v).1.symm)) ((wrap a u).2.trans (wrap b v).2.symm)))
  have e : σ.SameCycle x y := (constant_of_one_descent σ key one (σ.SameCycle x)
    (fun _ => propext Equiv.Perm.sameCycle_apply_right) x y).mp (.refl _ _)
  obtain ⟨n,e⟩ := e.exists_nat_pow_eq
  exact ⟨n,by rwa [Equiv.Perm.coe_pow] at e⟩

include hn hv hb hs hex mem hc hr hd

/-- Supply the orientation and twin involution independently, then
use the standard face successor and the endpoint uniqueness of the
existing cell library. This also covers unbounded faces. -/
theorem cells [Finite I] (cover : (⋃ i, Q i) = univ) :
    Nonempty (Data n v s Q) := by
  obtain ⟨τ,inv,twin⟩ := twins hn hv hb hs hex mem hc hr hd cover
  choose bit side using fun i => orientation (Q i) (v i) (hn i) (hv i) (hb i) (hs i) (hc i) (hr i)
  have bound (i k t) (m : t ∈ s i k) : 0 ≤ t ∧ t ≤ 1 :=
    ⟨((hex i k t).mp m).1,((hex i k t).mp m).2.1⟩
  have faces (i) :
      ∃ σ : Equiv.Perm (FaceCell (s i)),
        (∀ d, directedStart (v i) (bit i) (σ d) = directedEnd (v i) (bit i) d) ∧
        Function.Injective (directedStart (v i) (bit i) : FaceCell (s i) → Plane) ∧
        ∀ a b, ∃ m : ℕ, (σ : FaceCell (s i) → FaceCell (s i))^[m] a = b := by
    obtain ⟨f,h⟩ := face_successor (s i)
      (fun k => (hex i k 0).mpr ⟨le_rfl,zero_le_one,by simpa [edgePoint] using mem i k⟩)
      (fun k => (hex i k 1).mpr ⟨zero_le_one,le_rfl,by
        simpa [edgePoint] using mem i (ProblemStatement.next k)⟩) (bound i)
    exact orient_face _ _ _ f (face_successor_endpoint (v i) f h)
      (startPoint_injective (v i) (hn i) (hv i) (hs i) (s i) (bound i))
      (walk_cells f h)
  choose g endpoint inj cyc using faces
  have left i := cell_left_germ (Q i) (v i) (s i) (bit i) (bound i) (side i)
  have ne i := directed_endpoints_ne (v i) (hn i) (hv i) (bit i) (s := s i)
  refine ⟨⟨bit,g,τ,inv,fun d => (twin d).2.2,fun d => (twin d).2.1,endpoint,inj,cyc,left,ne,?_⟩⟩
  intro d
  exact left_germs_force_swap _ _ _ _ _ _ (ne _ (τ d).2)
    (by rw [directed_endpoint_set,directed_endpoint_set]
        exact occurrence_endpoint_pair v s V hex (τ d) d (twin d).2.1)
    (hd (twin d).2.2) (left _ (τ d).2) (left _ d.2)

end
end PolygonDissection.Research.RowGraph.Secant
