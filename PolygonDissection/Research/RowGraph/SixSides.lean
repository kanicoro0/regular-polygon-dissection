import PolygonDissection.Research.RowGraph.WholePairs
import PolygonDissection.Research.RowGraph.RimSign

/-! # An odd turn on six sides forces a pair of starts -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))

local notation "R" => Side D.s
local notation "J" => nearEnd D.s D.hs

open Equiv Equiv.Perm

variable (six : Fintype.card (Side D.s) = 6)
variable (trees : ∀ C, 0 < D.sCount C → D.disk C ∧ D.sCount C = 3)

include six trees

theorem six_parity {x y : R} (ne : x ≠ y) (g : Perm R) (inv : Function.Involutive g)
    (fixed : ∀ z, g z = z ↔ z = x ∨ z = y)
    (path : ∀ s, s ≠ x →
      (N).cut.cls (D.rightPort s false) = (N).cut.cls (D.rightPort (g s) true)) : False := by
  have c := constant_fibre D.rightColour 3 (fun s => (D.colours s).trans ((trees _
    (card_pos.mpr ⟨_,mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,D.end₂_mem s false⟩⟩)).2))
  have signs := D.rim_sign p g x (fun j m => (trees j m).1) path
  have h : g.supportᶜ = {x,y} := by
    ext z
    simp only [mem_compl,mem_support,not_not,mem_insert,mem_singleton,fixed]
  have n := congrArg card h
  rw [card_compl,card_pair ne] at n
  rw [sign_pairing g inv,show g.support.card = 4 by omega,
    show (univ.image D.rightColour).card = 2 by omega] at signs
  exact (by decide : (-1 : ℤˣ) ^ (4 / (2:ℕ)) ≠ (-1) ^ (2 + (1:ℕ))) signs

variable {α : ℝ} (o : (D.wiring p).Ordered α) (bounds : ∀ j, ((D.wiring p).part j).Bounds)
include o bounds

/-- The path preserving start order occurs among pairs of whole
hexagon edges. No path through the other rim has to be traced. -/
theorem six_same_start {f g : (N).Block} (diff : f ≠ g) (pure : ¬ ((N).part g).Meets false)
    (lf : ((N).part f).sides true = 1) (lg : ((N).part g).sides true = 1)
    (rest : ∀ t, t ≠ f → t ≠ g → ((N).part t).Meets true → ((N).part t).tally WalkData.marks = 0) :
    ∃ s t, (N).move (D.rightPort s false) = D.rightPort t false := by
  by_contra! no
  obtain ⟨x,hx,ux⟩ := D.one_right p lf
  obtain ⟨y,hy,uy⟩ := D.one_right p lg
  have ne : x ≠ y := by rintro rfl;exact diff (hx.symm.trans hy)
  have sing (s) (u : s = x ∨ s = y) : ((N).part (D.rightBlock p s)).sides true = 1 := by
    rcases u with rfl|rfl
    · rw [hx];exact lf
    rw [hy];exact lg
  have q (s) (u : s ≠ x) (v : s ≠ y) :=
    rest _ (fun a => u (ux _ a)) (fun b => v (uy _ b)) (D.block_meets p s)
  obtain ⟨π₀,inv,fixed,edge⟩ := D.side_pairing p o bounds no sing q
  apply D.six_parity p six trees ne π₀ inv fixed
  intro s sx
  by_cases sy : s = y
  · rw [(fixed s).mpr (.inr sy),sy]
    exact D.path_right p (sing y (.inr rfl)) (by rw [hy];exact pure)
  rw [← edge s sx sy]
  exact ((N).cut.cls_move _).symm

end
end PolygonDissection.Research.RowGraph.Diagram
