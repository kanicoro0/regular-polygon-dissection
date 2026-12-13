import PolygonDissection.Research.RowGraph.SideSites
import PolygonDissection.Research.RowGraph.RimBlocks

/-! # Counting host sides in the actual row components -/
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

def rightPort (s : R) (b : Bool) : D.Intervals × Bool := (.inr (J s b),b)
def rightBlock (s : R) := (N).block (D.rightPort s true).1

theorem port_fixed (s : R) (b : Bool) : (N).join (D.rightPort s b) = D.rightPort s b := by
  apply (D.fix₂ _ _ _).mpr
  cases b
  · exact (join_fixed_other _ _ _).mpr (missing_gap _ _ s)
  exact (join_fixed _ _ _).mpr (missing_gap _ _ s)

theorem port_kind (s : R) (b : Bool) : (N).kind (D.rightPort s b).1 = true := by
  rw [D.wire_kind];rfl

theorem port_block (s : R) (b : Bool) :
    (N).block (D.rightPort s b).1 = D.rightBlock p s := by
  cases b
  · have e : (N).next (D.rightPort s true).1 = (D.rightPort s false).1 := by
      rw [D.wire_track];rfl
    rw [← e,Wiring.block_next];rfl
  rfl

theorem port_rep {d} (fixed : (N).join d = d) (right : (N).kind d.1 = true) :
    ∃ s, D.rightPort s d.2 = d := by
  obtain ⟨i,b⟩ := d
  have c := D.fixed_at_corner p i b fixed
  have r : D.site (i,b) ∈ D.rightSet := c.resolve_left fun l =>
    Bool.noConfusion (right.symm.trans ((D.wire_kind p (i,b)).trans (D.bipartite.left _ l)))
  obtain ⟨s,t⟩ := D.end₂_all r b
  have u := (D.two_ends p _ c b).unique ⟨D.port_fixed p s b,t⟩ ⟨fixed,rfl⟩
  exact ⟨s,Prod.ext u rfl⟩

theorem block_meets (s : R) : ((N).part (D.rightBlock p s)).Meets true :=
  ((N).meets_iff _ _).mpr ⟨_,rfl,D.port_fixed p s true,D.port_kind p s true⟩

theorem right_block_count (B : (N).Block) :
    ((N).part B).sides true = (univ.filter (fun s : R => D.rightBlock p s = B)).card := by
  let U := (N).part B
  let A := univ.filter (fun s : R => D.rightBlock p s = B)
  let T := univ.filter (fun d => U.join d = d ∧ U.kind d.1 = true)
  have size : U.tally (fun v => v.visits true) = T.card := by
    simp only [Wiring.tally,Wiring.record,sum_fibre,T,card_eq_sum_ones,sum_filter]
    exact sum_congr rfl fun d _ => by split_ifs <;> rfl
  let f' (x : R × Bool) (h : x ∈ A ×ˢ univ) : (N).Within B × Bool :=
    (⟨(D.rightPort x.1 x.2).1,(D.port_block p _ _).trans (mem_filter.mp (mem_product.mp h).1).2⟩,x.2)
  have same (x hx) : (N).includePort B (f' x hx) = D.rightPort x.1 x.2 := rfl
  have count : (A ×ˢ (univ : Finset Bool)).card = T.card := by
    apply card_bij f'
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_,D.port_kind p _ _⟩
      apply (N).include_inj B
      rw [(N).include_link,same x hx,D.port_fixed]
    · intro x hx y hy e
      have z := congrArg ((N).includePort B) e
      rw [same x hx,same y hy] at z
      exact Prod.ext (D.right.near_unique _ _ (Sum.inr.inj (congrArg Prod.fst z)))
        (show x.2 = y.2 from congrArg (fun d : D.Intervals × Bool => d.2) z)
    intro d m
    obtain ⟨j,k⟩ := (mem_filter.mp m).2
    have a : (N).join ((N).includePort B d) = (N).includePort B d := by
      rw [← (N).include_link,j]
    obtain ⟨s,e⟩ := D.port_rep p a k
    have here : D.rightBlock p s = B := by
      rw [← D.port_block p s ((N).includePort B d).2,e]
      exact d.1.property
    refine ⟨(s,d.2),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,here⟩,mem_univ _⟩,?_⟩
    exact (N).include_inj B e
  change U.tally (fun v => v.visits true) / 2 = A.card
  rw [size,← count,card_product,card_univ,Fintype.card_bool]
  omega

theorem one_right {B} (n : ((N).part B).sides true = 1) :
    ∃! s, D.rightBlock p s = B := by
  rw [D.right_block_count] at n
  obtain ⟨s,h⟩ := card_eq_one.mp n
  have e (u) : D.rightBlock p u = B ↔ u = s := by
    have k := congrArg (fun t : Finset R => u ∈ t) h
    simpa only [mem_filter,mem_univ,true_and,mem_singleton] using Iff.of_eq k
  exact ⟨s,(e _).mpr rfl,fun _ => (e _).mp⟩

theorem path_right {s} (one : ((N).part (D.rightBlock p s)).sides true = 1)
    (off : ¬ ((N).part (D.rightBlock p s)).Meets false) :
    (N).cut.cls (D.rightPort s false) = (N).cut.cls (D.rightPort s true) := by
  let x : Leaf (N).join := ⟨_,D.port_fixed p s false⟩
  let d := ((N).cut.other x).val
  have eq : (N).cut.cls d = (N).cut.cls (D.rightPort s false) := (N).cut.cls_other x
  have fixed : (N).join d = d := ((N).cut.other x).property
  have block : (N).block d.1 = D.rightBlock p s :=
    (congrArg (N).district eq).trans (D.port_block p s false)
  have kind : (N).kind d.1 = true := by
    cases k : (N).kind d.1
    · exact (off (((N).meets_iff _ _).mpr ⟨d,block,fixed,k⟩)).elim
    rfl
  obtain ⟨t,e⟩ := D.port_rep p fixed kind
  have b := (D.port_block p t d.2).symm.trans ((congrArg (fun z => (N).block z.1) e).trans block)
  obtain rfl := (D.one_right p one).unique b (show D.rightBlock p s = D.rightBlock p s from rfl)
  cases a : d.2
  · rw [a] at e
    exact ((N).cut.other_ne x (Subtype.ext e.symm)).elim
  rw [a] at e
  exact eq.symm.trans (congrArg (N).cut.cls e.symm)

end
end PolygonDissection.Research.RowGraph.Diagram
