import PolygonDissection.LeafRawBridge

/-! Intrinsic corners on the same directed subdivision witness.
The subtype is not a second subdivision or a new numbering. -/
namespace PolygonDissection.LeafCornerOccurrences
open Set ProblemStatement LeafRigidCorners LeafRawBridge
open CellOwnerWitness CellFaceOrder DirectedCells GeometricSubdivision
noncomputable section

variable {A : Type*} {n : A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : A → Set Plane}
variable (D : Data n v s Q)

abbrev Corner := {d : Occurrence n s // trueCorner (Q d.1) (D.start d)}

theorem corner_occurrence (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (i : A) (p : Plane) (hp : trueCorner (Q i) p) :
    ∃! d : Occurrence n s, d.1 = i ∧ D.start d = p := by
  obtain ⟨k,hk⟩ := trueCorner_is_raw_vertex (Q i) (v i)
    (hn i) (hv i) (hb i) (hs i) p hp
  have hpV : p ∈ V := hk ▸ hvmem i k
  obtain ⟨d,hd,he⟩ := CellIncidence.incident_owner D V hb hex hvmem i p hpV hp.1
  refine ⟨d,⟨hd,he⟩,?_⟩
  intro b h
  exact raw_owner_start_injective D b d (h.1.trans hd.symm) (h.2.trans he.symm)

theorem corner_point_injective :
    Function.Injective (fun d : Corner D => (d.val.1,D.start d.val)) := by
  intro a b h
  apply Subtype.ext
  exact raw_owner_start_injective D a.val b.val
    (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Coordinate representation, with the owner retained even when distinct
pieces have a corner at the same point. -/
abbrev IntrinsicCorner (Q : A → Set Plane) :=
  {ip : A × Plane // trueCorner (Q ip.1) ip.2}

def cornerCoordinates (d : Corner D) : IntrinsicCorner Q :=
  ⟨(d.val.1,D.start d.val),d.property⟩

theorem cornerCoordinates_bijective (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) :
    Function.Bijective (cornerCoordinates D) := by
  constructor
  · intro a b h
    exact corner_point_injective D (congrArg Subtype.val h)
  · rintro ⟨⟨i,p⟩,hp⟩
    obtain ⟨d,⟨hd,he⟩,_⟩ := corner_occurrence D V hn hv hb hs hex hvmem i p hp
    have hcorner : trueCorner (Q d.1) (D.start d) := by
      rw [hd,he]
      exact hp
    refine ⟨⟨d,hcorner⟩,?_⟩
    apply Subtype.ext
    exact Prod.ext hd he

end
end PolygonDissection.LeafCornerOccurrences
