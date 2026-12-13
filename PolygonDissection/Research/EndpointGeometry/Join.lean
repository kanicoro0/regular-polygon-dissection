import PolygonDissection.Research.EndpointGeometry.Flags
import PolygonDissection.LeafPairTransport

/-! # Remove exact piece pairs and cut the full pairing at the exterior face -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafPairTransport
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "K" => fullJoin w h
def Exterior (d : Flag w) := w.edges.owner d.1 = none
def Exact (d : Flag w) := ¬ Exterior w d ∧
  ∃ y : Corner D, w.edges.owner y ≠ none ∧ reverseEnds w d.1 y

theorem exact_partner (d : Flag w) (hd : Exact w d) : Exact w (K d) := by
  obtain ⟨hr,y,hy,he⟩ := hd
  rcases d with ⟨x,b⟩
  rw [fullJoin_exact w h he b]
  exact ⟨hy,x,hr,he.2.symm,he.1.symm⟩

theorem exact_iff (d : Flag w) : Exact w (K d) ↔ Exact w d :=
  ⟨fun e => fullJoin_involutive w h d ▸ exact_partner w h _ e, exact_partner w h d⟩

abbrev Free := {d : Flag w // ¬ Exterior w d ∧ ¬ Exact w d}
abbrev Outside := {d : Flag w // Exterior w d}

/-- Only a pairing incident with the exterior true-corner flag is cut. -/
def localJoin (d : Free w) : Free w := by
  classical
  exact if ext : Exterior w (K d.val) then d else
    ⟨K d.val,ext,fun ex => d.property.2 ((exact_iff w h _).mp ex)⟩

theorem fixed_iff (d : Free w) : localJoin w h d = d ↔ Exterior w (K d.val) := by
  classical
  unfold localJoin
  split
  · simp [*]
  · refine ⟨fun eq => False.elim (fullJoin_owner_ne w h _ (congrArg (fun z : Free w => w.edges.owner z.val.1) eq)),
      fun ext => False.elim (‹¬ _› ext)⟩

theorem join_twice : Function.Involutive (localJoin w h) := by
  classical
  intro d
  by_cases ext : Exterior w (K d.val)
  · rw [(fixed_iff w h d).mpr ext,(fixed_iff w h d).mpr ext]
  · apply Subtype.ext
    simp only [localJoin,dif_neg ext,fullJoin_involutive w h d.val,dif_neg d.property.1]

theorem join_point (d : Free w) : foot w (localJoin w h d).val = foot w d.val := by
  classical
  unfold localJoin
  split
  · rfl
  · exact fullJoin_foot w h _

theorem join_owner (d : Free w) (move : localJoin w h d ≠ d) :
    w.edges.owner (localJoin w h d).val.1 ≠ w.edges.owner d.val.1 := by
  classical
  have hn := mt (fixed_iff w h d).mpr move
  simp only [localJoin,dif_neg hn]
  exact fullJoin_owner_ne w h _

private theorem mate_real (e : Outside w) : ¬ Exterior w (K e.val) := fun he =>
  fullJoin_owner_ne w h e.val (he.trans e.property.symm)

private def fromExterior (e : Outside w) : Free w :=
  ⟨K e.val,mate_real w h e,fun ex => ((exact_iff w h _).mp ex).1 e.property⟩

/-- Pointwise bijection, including at split host corners. No choice of a
piece to own a host corner is made. -/
def fixedEquivExterior : Leaf (localJoin w h) ≃ Outside w where
  toFun d := ⟨K d.val.val,(fixed_iff w h d.val).mp d.property⟩
  invFun e := ⟨fromExterior w h e,(fixed_iff w h _).mpr (by
    change Exterior w (K (K e.val)); rw [fullJoin_involutive]; exact e.property)⟩
  left_inv _ := Subtype.ext (Subtype.ext (fullJoin_involutive w h _))
  right_inv _ := Subtype.ext (fullJoin_involutive w h _)

theorem fixedEquiv_foot (d : Leaf (localJoin w h)) :
    foot w ((fixedEquivExterior w h) d).val = foot w d.val.val := fullJoin_foot w h _

end
end PolygonDissection.Research.EndpointGeometry
