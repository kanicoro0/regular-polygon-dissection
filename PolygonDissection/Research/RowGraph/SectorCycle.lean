import PolygonDissection.Research.RowGraph.FanTree
import PolygonDissection.Research.RowGraph.Site

/-! # The cycle of sectors at an actual vertex

The raw rotation contains the flat subdivision sectors. Skipping them
preserves a single cycle on the true corners, including an exterior
corner when present.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealPieces Equiv Equiv.Perm
variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
local notation "σ" => sectorPerm w h


theorem sector_cycle (x y : X) :
    (σ).SameCycle x y ↔ w.data.start x.val = w.data.start y.val := by
  constructor
  · exact cycle_constant (fun a : X => w.data.start a.val) (next_start w h) («σ» := sectorPerm w h)
  intro eq
  have walk (n : ℕ) : ∃ z : X, (σ).SameCycle x z ∧
      (w.data.rho^[n] x.val = z.val ∨
      (w.data.rho^[n] x.val = w.data.rho z.val ∧ ¬ IsCorner w (w.data.rho z.val))) := by
    induction n with
    | zero => exact ⟨x,.rfl,.inl rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨z,xz,hz|⟨hz,hf⟩⟩ := ih
      · rw [hz]
        by_cases c : IsCorner w (w.data.rho z.val)
        · refine ⟨_,xz.apply_right,.inl ?_⟩
          change _ = (nextSector w h z).val
          rw [nextSector,dif_pos c]
        exact ⟨z,xz,.inr ⟨rfl,c⟩⟩
      · refine ⟨_,xz.apply_right,.inl ?_⟩
        change _ = (nextSector w h z).val
        rw [hz,nextSector,dif_neg hf]
  obtain ⟨n,hn⟩ := w.rotation _ _ eq
  obtain ⟨z,xz,hz|⟨hz,hf⟩⟩ := walk n
  · exact (Subtype.ext (hz.symm.trans hn) : z = y) ▸ xz
  exact (hf ((hn.symm.trans hz) ▸ y.property)).elim

theorem arm_foot (x : X) (b : Bool) : foot w (fromCorner w x b) = w.data.start x.val := by
  rw [← corner_foot,fromCorner,Equiv.apply_symm_apply]

theorem arm_owner (x : X) (b : Bool) : w.edges.owner (fromCorner w x b).1 = x.val.1 := by
  rw [← corner_owner,fromCorner,Equiv.apply_symm_apply]

theorem arm_join (x : X) :
    fullJoin w h (fromCorner w x false) = fromCorner w (σ x) true := by
  rw [fullJoin,fromCorner,Equiv.apply_symm_apply]
  rfl

/-- Constancy on the whole fan when, apart from one owner, both arms
of every sector at the point already agree. -/
theorem fan_constant {B : Type*} (c : Flag w → B) (stable : ∀ d, c (fullJoin w h d) = c d)
    {p : Plane} {k : Option K}
    (one : ∀ i : X, w.data.start i.val = p →
      c (fromCorner w i true) ≠ c (fromCorner w i false) → i.val.1 = k)
    {d e : Flag w} (hd : foot w d = p) (he : foot w e = p) : c d = c e := by
  let val (x : X) := c (fromCorner w x true)
  have step (x : X) : val (σ x) = c (fromCorner w x false) := by
    rw [← stable (fromCorner w x false),arm_join]
  have uniform (x y : X) (hx : w.data.start x.val = p) (hy : w.data.start y.val = p) :
      val x = val y := by
    apply cyclic_constant (sectorPerm w h) val ((sector_cycle w h x y).mpr (hx.trans hy.symm))
    intro i j xi xj ni nj
    rw [step] at ni nj
    have hi := ((sector_cycle w h x i).mp xi).symm.trans hx
    have hj := ((sector_cycle w h x j).mp xj).symm.trans hx
    exact Subtype.ext (LeafRawBridge.raw_owner_start_injective D _ _
      ((one i hi ni).trans (one j hj nj).symm) (hi.trans hj.symm))
  have on_arm (a : Flag w) (ha : foot w a = p) : ∃ z : X, w.data.start z.val = p ∧ c a = val z := by
    obtain ⟨⟨x,b⟩,rfl⟩ := (atCorner w).symm.surjective a
    change foot w (fromCorner w x b) = p at ha
    rw [arm_foot] at ha
    cases b
    · exact ⟨_,(next_start w h x).trans ha,(step x).symm⟩
    exact ⟨x,ha,rfl⟩
  obtain ⟨x,hx,eq⟩ := on_arm d hd
  obtain ⟨y,hy,ey⟩ := on_arm e he
  exact eq.trans ((uniform x y hx hy).trans ey.symm)

abbrev RealFlag := Piece w × Bool
abbrev rawFlag (a : RealFlag w) : Flag w := (a.1.val,a.2)
abbrev takeReal (d : Flag w) (hd : ¬Exterior w d) : RealFlag w := (realEdge w hd,d.2)
abbrev realFree (d : Free w) : RealFlag w := takeReal w d.val d.property.1

theorem across_exterior {d : Flag w} (hd : Exterior w d) : ¬ Exterior w (fullJoin w h d) :=
  fun e => fullJoin_owner_ne w h _ (Eq.trans e (Eq.symm hd))

def cap (d : Flag w) : RealFlag w :=
  if ext : Exterior w d then takeReal w _ (across_exterior w h ext) else takeReal w d ext

theorem cap_real {d : Flag w} (hd : ¬Exterior w d) : cap w h d = takeReal w d hd :=
  dif_neg hd

theorem cap_out {d : Flag w} (hd : Exterior w d) :
    ∃ a : Free w, cap w h d = realFree w a ∧ localJoin w h a = a ∧ foot w a.val = foot w d := by
  have f := across_exterior w h hd
  let a : Free w := ⟨fullJoin w h d, f, fun e => ((exact_iff w h d).mp e).1 hd⟩
  refine ⟨a,dif_pos hd,(fixed_iff w h a).mpr ?_,fullJoin_foot w h d⟩
  change Exterior w (fullJoin w h (fullJoin w h d))
  rwa [fullJoin_involutive]
variable {B : Type*} (g : RealFlag w → B)
variable (pairs : ∀ x y : Piece w, reverseEnds w x.val y.val → ∀ b, g (x,b) = g (y,!b))
variable (link : ∀ a : Free w, g (realFree w (localJoin w h a)) = g (realFree w a))
variable (caps : ∀ a b : Free w, localJoin w h a = a → localJoin w h b = b →
  foot w a.val = foot w b.val → g (realFree w a) = g (realFree w b))

include pairs link in
theorem cap_stable (d : Flag w) : g (cap w h (fullJoin w h d)) = g (cap w h d) := by
  by_cases ext : Exterior w d
  · rw [cap_real w h (across_exterior w h ext),cap,dif_pos ext]
  by_cases ext' : Exterior w (fullJoin w h d)
  · have eq : cap w h (fullJoin w h d) = takeReal w _ (across_exterior w h ext') := dif_pos ext'
    rw [eq]
    have t := cap_real w h (across_exterior w h ext')
    rw [← t,fullJoin_involutive]
  rw [cap_real w h ext,cap_real w h ext']
  by_cases ex : Exact w d
  · obtain ⟨_,y,hy,r⟩ := ex
    rcases d with ⟨x,b⟩
    have eq : takeReal w _ ext' = (realEdge w hy,!b) := by
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst (fullJoin_exact w h r b)
      exact congrArg (fun a : Flag w => a.2) (fullJoin_exact w h r b)
    rw [eq]
    exact (pairs _ _ r b).symm
  let a : Free w := ⟨d,ext,ex⟩
  have eq : realFree w (localJoin w h a) = takeReal w _ ext' := by
    simp only [localJoin,a,dif_neg ext']
  rw [← eq]
  exact link a

include pairs link caps in
theorem real_fan_constant {p : Plane} {k : Option K}
    (one : ∀ a b : RealFlag w, foot w (rawFlag w a) = p → foot w (rawFlag w b) = p →
      w.edges.owner a.1.val = w.edges.owner b.1.val → g a ≠ g b → w.edges.owner a.1.val = k)
    {a b : RealFlag w} (ha : foot w (rawFlag w a) = p) (hb : foot w (rawFlag w b) = p) :
    g a = g b := by
  have eq (d : RealFlag w) : cap w h (rawFlag w d) = d := cap_real w h (d := rawFlag w d) (real_ne w d.1)
  suffices g (cap w h (rawFlag w a)) = g (cap w h (rawFlag w b)) by rwa [eq,eq] at this
  refine fan_constant w h (fun d => g (cap w h d)) (cap_stable w h g pairs link)
    (k := k) ?_ ha hb
  intro i hi change'
  dsimp only at change'
  have hf (b : Bool) := (arm_foot w i b).trans hi
  by_cases ext : i.val.1 = none
  · have outside (b : Bool) : Exterior w (fromCorner w i b) := (arm_owner w i b).trans ext
    obtain ⟨d,hd,fd,ed⟩ := cap_out w h (outside true)
    obtain ⟨e,he,fe,ee⟩ := cap_out w h (outside false)
    exfalso
    apply change'
    rw [hd,he]
    exact caps d e fd fe ((ed.trans (hf true)).trans (ee.trans (hf false)).symm)
  have real (b : Bool) : ¬Exterior w (fromCorner w i b) :=
    fun t => ext ((arm_owner w i b).symm.trans t)
  rw [cap_real w h (real true),cap_real w h (real false)] at change'
  exact (arm_owner w i true).symm.trans (one (takeReal w _ (real true)) (takeReal w _ (real false))
    (hf true) (hf false) ((arm_owner w i true).trans (arm_owner w i false).symm) change')

end
end PolygonDissection.Research.RowGraph
