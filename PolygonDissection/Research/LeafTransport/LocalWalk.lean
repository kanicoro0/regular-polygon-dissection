import PolygonDissection.Research.LeafTransport.CornerTree

/-! # Using component rank for walks given in the full angle graph -/
namespace PolygonDissection.Research.LeafTransport.CornerTree
open SimpleGraph LeafVDComponent
variable {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}

private theorem getVert_map (f : G →g H) {a b : U} (p : G.Walk a b) (i : ℕ) :
    (p.map f).getVert i = f (p.getVert i) := by
  induction p generalizing i with
  | nil => rfl
  | cons h p ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem nonbacktracking_map (f : G →g H) (hf : Function.Injective f)
    {a b : U} (p : G.Walk a b) : Nonbacktracking (p.map f) ↔ Nonbacktracking p := by
  unfold Nonbacktracking
  simp only [getVert_map, hf.ne_iff, Walk.length_map]

/-- A walk in a vertex set closed under adjacency lifts without any path choice. -/
private def restrictWalk (s : Set U) (hs : ∀ a ∈ s, ∀ b, G.Adj a b → b ∈ s) :
    {a b : U} → (p : G.Walk a b) → (ha : a ∈ s) → (hb : b ∈ s) →
      (G.induce s).Walk ⟨a,ha⟩ ⟨b,hb⟩
  | _, _, .nil, _, _ => .nil
  | a, _, .cons (v := z) h p, ha, hb =>
    .cons (show (G.induce s).Adj ⟨a,ha⟩ ⟨z,hs a ha z h⟩ from h) (restrictWalk s hs p _ hb)

private theorem map_restrict (s : Set U) (hs) {a b : U} (p : G.Walk a b) (ha hb) :
    (restrictWalk s hs p ha hb).map (SimpleGraph.Embedding.induce s).toHom = p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [restrictWalk, Walk.map_cons]; congr 1; apply ih

variable {V E : Type*} (u v : E → V) (r : V)

private def member : Set (V ⊕ E) := Sum.elim (Connected u v r) (fun e => Connected u v r (u e))

private theorem closed_mem (a : V ⊕ E) (ha : a ∈ member u v r) (b : V ⊕ E)
    (h : (subdivision u v).Adj a b) : b ∈ member u v r := by
  cases a with
  | inl x =>
    cases b with
    | inl y => exact False.elim h
    | inr e =>
      change Connected u v r x at ha
      rcases h with h|h <;> subst x
      · exact ha
      · exact (edge_connected_iff u v r e).mpr ha
  | inr e =>
    cases b with
    | inr f => exact False.elim h
    | inl x =>
      rcases h with h|h <;> subst x
      · exact ha
      · exact (edge_connected_iff u v r e).mp ha

private def localVertex : member u v r → CV u v r ⊕ CE u v r
  | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
  | ⟨.inr e,h⟩ => .inr ⟨e,h⟩

private def localHom : (subdivision u v).induce (member u v r) →g
    subdivision (src u v r) (dst u v r) where
  toFun := localVertex u v r
  map_rel' := by
    rintro ⟨x|e,hx⟩ ⟨y|f,hy⟩ ha
    · exact False.elim ha
    · rcases ha with h|h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rcases ha with h|h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · exact False.elim ha

/-- The two walks may be supplied in the *full* subdivided multigraph.
Only their component needs rank zero. Equality includes the complete ordered
sequence of intermediate owners and edge occurrences. -/
theorem walk_unique_at_rank_zero [Finite V] [Finite E] (ht : rank u v r = 0)
    {a b : V} (ha : Connected u v r a) (hb : Connected u v r b)
    (p q : (subdivision u v).Walk (.inl a) (.inl b))
    (hp : Nonbacktracking p) (hq : Nonbacktracking q) : p = q := by
  let s := member u v r
  let inc := (SimpleGraph.Embedding.induce (G := subdivision u v) s).toHom
  let loc := localHom u v r
  have inj : Function.Injective loc := by
    rintro ⟨x|e,hx⟩ ⟨y|f,hy⟩ h <;> cases h <;> rfl
  let lift := fun (w : (subdivision u v).Walk (.inl a) (.inl b)) =>
    restrictWalk s (closed_mem u v r) w ha hb
  have forget (w) : (lift w).map inc = w := map_restrict _ _ _ _ _
  have nb (w) (hw : Nonbacktracking w) : Nonbacktracking ((lift w).map loc) := by
    apply (nonbacktracking_map loc inj _).mpr
    apply (nonbacktracking_map inc Subtype.val_injective _).mp
    rwa [forget]
  have eq := component_walk_unique u v r ht _ _ (nb p hp) (nb q hq)
  have el := Walk.map_injective_of_injective inj _ _ eq
  simpa only [forget] using congrArg (fun w => w.map inc) el

end PolygonDissection.Research.LeafTransport.CornerTree
