import PolygonDissection.Research.RowGraph.Subtrack

/-! # Restricting the measured links to an actual connected component -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

variable {I : Type*}

namespace Wiring
variable (W : Wiring I)

def Related (i j : I) := W.next i = j ∨ W.swap i = j

abbrev Block := Quotient (Relation.EqvGen.setoid W.Related)
def block : I → W.Block := Quotient.mk _

theorem block_eq (i j) : W.block i = W.block j ↔ Relation.EqvGen W.Related i j :=
  Quotient.eq

@[simp] theorem block_next (i : I) : W.block (W.next i) = W.block i :=
  ((W.block_eq _ _).mpr (.rel _ _ (.inl rfl))).symm
@[simp] theorem block_swap (i : I) : W.block (W.swap i) = W.block i :=
  ((W.block_eq _ _).mpr (.rel _ _ (.inr rfl))).symm
@[simp] theorem block_prev (i : I) : W.block (W.next.symm i) = W.block i :=
  by rw [← W.block_next (W.next.symm i),Equiv.apply_symm_apply]

abbrev Within (b : W.Block) := {i // W.block i = b}
variable (b : W.Block)
theorem inhabited : Nonempty (W.Within b) := by
  obtain ⟨i,rfl⟩ := Quotient.mk_surjective b
  exact ⟨⟨i,rfl⟩⟩

def part : Wiring (W.Within b) where
  next := W.next.subtypePerm (fun _ => by rw [W.block_next])
  l x := W.l x.val
  r x := W.r x.val
  kind x := W.kind x.val
  swap x := ⟨W.swap x.val,(W.block_swap x.val).trans x.property⟩
  flip x := W.flip x.val
  swap_inv x := Subtype.ext (W.swap_inv x.val)
  swap_ne x e := W.swap_ne x.val (congrArg Subtype.val e)
  flip_swap x := W.flip_swap x.val
  iso x := W.iso x.val

theorem embedding : Track.Embeds (W.part b).toTrack W.toTrack Subtype.val :=
  ⟨Subtype.val_injective,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem ordered_part [Finite I] {α : ℝ} (ok : W.Ordered α) : (W.part b).Ordered α :=
  (W.embedding b).ordered ok

theorem connected_part : (W.part b).Connected := by
  have lift {i j : I} (e : Relation.EqvGen W.Related i j) :
      ∀ (hi : W.block i = b) (hj : W.block j = b),
        Relation.EqvGen (W.part b).Related ⟨i,hi⟩ ⟨j,hj⟩ := by
    induction e with
    | rel i j u =>
      intro hi hj
      exact .rel _ _ (u.imp (fun c => Subtype.ext c) (fun c => Subtype.ext c))
    | refl => exact fun _ _ => .refl _
    | symm _ _ _ h => exact fun hi hj => .symm _ _ (h hj hi)
    | trans i k j e _ a c =>
      intro hi hj
      have hk := ((W.block_eq _ _).mpr e).symm.trans hi
      exact .trans _ _ _ (a hi hk) (c hk hj)
  exact fun x y => lift ((W.block_eq _ _).mp (x.property.trans y.property.symm)) x.property y.property

def includePort (d : W.Within b × Bool) : I × Bool := (d.1.val,d.2)

theorem include_inj : Function.Injective (W.includePort b) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun t : I × Bool => t.2) e)

theorem include_move (d) : W.includePort b ((W.part b).move d) = W.move (W.includePort b d) := rfl

theorem include_link (d) : W.includePort b ((W.part b).join d) = W.join (W.includePort b d) := by
  suffices ∀ i t, W.includePort b ((W.part b).join ((W.part b).port i t)) =
      W.join (W.includePort b ((W.part b).port i t)) from
    (W.part b).port_at d ▸ this ((W.part b).node d) d.2
  intro i t
  have map (s) : W.includePort b ((W.part b).port i s) = W.port i.val s := by cases s <;> rfl
  rw [Track.join_port,map,Track.join_port]
  by_cases h : W.gap i.val
  · rw [if_pos h,if_pos ((W.embedding b).gap i |>.mp h),map]
  rw [if_neg h,if_neg (mt ((W.embedding b).gap i).mpr h),map]

theorem include_reach (x : W.Within b × Bool) (y : I × Bool) :
    Reach W.move W.join (W.includePort b x) y ↔
      ∃ z, Reach (W.part b).move (W.part b).join x z ∧ W.includePort b z = y := by
  constructor
  · intro r
    induction r with
    | refl => exact ⟨_,.refl,rfl⟩
    | tail _ step ih =>
      obtain ⟨z,hz,rfl⟩ := ih
      rcases step with e|e
      · exact ⟨_,hz.tail (.inl rfl),(W.include_move b z).trans e.symm⟩
      exact ⟨_,hz.tail (.inr rfl),(W.include_link b z).trans e.symm⟩
  rintro ⟨z,hz,rfl⟩
  exact map_reach _ _ _ _ _ (W.include_move b) (W.include_link b) hz

theorem reach_iff (x y : W.Within b × Bool) :
    Reach W.move W.join (W.includePort b x) (W.includePort b y) ↔
    Reach (W.part b).move (W.part b).join x y := by
  rw [W.include_reach]
  exact ⟨fun ⟨_,hz,e⟩ => W.include_inj b e ▸ hz,fun e => ⟨_,e,rfl⟩⟩

theorem block_move (d : I × Bool) : W.block (W.move d).1 = W.block d.1 := W.block_swap _

theorem block_join (d : I × Bool) : W.block (W.join d).1 = W.block d.1 := by
  let p : W.Within (W.block d.1) × Bool := (⟨d.1,rfl⟩,d.2)
  have a : W.block (W.includePort _ ((W.part _).join p)).1 = W.block d.1 :=
    ((W.part _).join p).1.property
  rw [include_link] at a
  exact a

end Wiring

end
end PolygonDissection.Research.RowGraph
