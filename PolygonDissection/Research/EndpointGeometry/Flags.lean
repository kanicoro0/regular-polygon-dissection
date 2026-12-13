import PolygonDissection.Research.EndpointGeometry.Fan
import PolygonDissection.LeafTrueEdgeSide

/-! # Pair endpoint occurrences before removing exterior and exact flags -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTrueRuns LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)
local notation "D" => w.data
abbrev Flag := Corner D × Bool

/-- Incoming at the end of a true edge is incoming at its next true corner. -/
def atCorner : Flag w ≃ Corner D × Bool where
  toFun f := (if f.2 then truePerm D f.1 else f.1, f.2)
  invFun f := (if f.2 then (truePerm D).symm f.1 else f.1, f.2)
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp

def foot (f : Flag w) := if f.2 then w.edges.q f.1 else w.edges.p f.1

private def swapSides {T : Type*} (s : Equiv.Perm T) : T × Bool → T × Bool
  | (x,false) => (s x,true)
  | (x,true) => (s.symm x,false)

private theorem swap_twice {T : Type*} (s : Equiv.Perm T) : Function.Involutive (swapSides s) := by
  rintro ⟨x,b⟩; cases b <;> simp [swapSides]

def fullJoin (h : RayUnique w) (d : Flag w) : Flag w :=
  (atCorner w).symm (swapSides (sectorPerm w h) (atCorner w d))

theorem fullJoin_involutive (h : RayUnique w) : Function.Involutive (fullJoin w h) := by
  intro d
  simp only [fullJoin,Equiv.apply_symm_apply,swap_twice _ _,Equiv.symm_apply_apply]

theorem corner_foot (d : Flag w) : w.data.start ((atCorner w d).1.val) = foot w d := by
  rcases d with ⟨a,b⟩; cases b <;> rfl

theorem corner_owner (d : Flag w) : (atCorner w d).1.val.1 = w.edges.owner d.1 := by
  rcases d with ⟨a,b⟩; cases b
  · rfl
  · exact nextTrue_owner D a

theorem fullJoin_foot (h : RayUnique w) (d : Flag w) : foot w (fullJoin w h d) = foot w d := by
  rw [← corner_foot,← corner_foot,fullJoin,Equiv.apply_symm_apply]
  rcases atCorner w d with ⟨a,b⟩
  cases b
  · exact next_start w h a
  · exact (next_start w h ((sectorPerm w h).symm a)).symm.trans
      (congrArg (fun c : Corner D => w.data.start c.val) ((sectorPerm w h).apply_symm_apply a))

theorem fullJoin_owner_ne (h : RayUnique w) (d : Flag w) :
    w.edges.owner (fullJoin w h d).1 ≠ w.edges.owner d.1 := by
  rw [← corner_owner,← corner_owner,fullJoin,Equiv.apply_symm_apply]
  rcases atCorner w d with ⟨a,b⟩
  cases b
  · exact next_owner_ne w h a
  · have hn := next_owner_ne w h ((sectorPerm w h).symm a)
    rw [Equiv.apply_symm_apply] at hn
    exact hn.symm

def reverseEnds (x y : Corner D) := w.edges.p x = w.edges.q y ∧ w.edges.q x = w.edges.p y

def vector (a b : Plane) : ℂ := ⟨b.1-a.1,b.2-a.2⟩

theorem first_ray (x : Corner D) :
    (vector (w.edges.p x) (w.edges.q x)).arg = (ray D x.val).arg := by
  obtain ⟨k,hk,hx,hy,_,_⟩ := LeafTrueRunSegments.trueRun_chord D w.vertices w.size w.distinct
    w.boundary w.intersections w.exactParams w.vertex_mem _ (trueRun_spec D x).1 rfl
  have eq : vector (w.edges.p x) (w.edges.q x) = (k : ℂ) * ray D x.val := by
    change vector _ (w.data.start (nextTrue D x).val) = _
    rw [nextTrue_point]
    apply Complex.ext <;> simpa [vector,ray] using (by first | exact hx | exact hy)
  rw [eq,Complex.arg_real_mul _ hk]

theorem last_ray (x : Corner D) :
    (vector (w.edges.q x) (w.edges.p x)).arg = (ray D (w.data.twin (trueLast D x))).arg := by
  obtain ⟨k,hk,hx,hy⟩ := LeafTrueEdgeCoverage.run_last_ratio D w.vertices w.size w.distinct
    w.boundary w.intersections w.exactParams w.vertex_mem _ (trueRun_spec D x).1 rfl
  have eq : vector (w.edges.q x) (w.edges.p x) = (k : ℂ) * ray D (w.data.twin (trueLast D x)) := by
    change vector (w.data.start (nextTrue D x).val) (w.data.start x.val) = _
    rw [nextTrue_point]
    have hs : w.data.start (w.data.twin (trueLast D x)) = w.data.finish (trueLast D x) := (w.data.twin_reverse _).1
    have ht : w.data.finish (w.data.twin (trueLast D x)) = w.data.start (trueLast D x) := (w.data.twin_reverse _).2
    apply Complex.ext <;> simp [vector,ray,hs,ht] <;> linarith
  rw [eq,Complex.arg_real_mul _ hk]

private theorem exact_out (h : RayUnique w) {x y : Corner D} (e : reverseEnds w x y) :
    fullJoin w h (x,false) = (y,true) := by
  have eq : x.val = w.data.twin (trueLast D y) := by
    apply same_ray w h
    · exact e.1.trans ((nextTrue_point D y).trans (w.data.twin_reverse _).1.symm)
    · rw [← first_ray,← last_ray,e.1,e.2]
  have rot : w.data.rho x.val = (nextTrue D y).val := by
    rw [eq]; change w.data.phi (w.data.twin (w.data.twin _)) = _; rw [w.data.twin_involutive]; rfl
  have yes : IsCorner w (w.data.rho x.val) := rot ▸ (nextTrue D y).property
  have s : sectorPerm w h x = truePerm D y := by
    apply Subtype.ext
    change (nextSector w h x).val = _
    simp only [nextSector,dif_pos yes]; exact rot
  apply (atCorner w).injective
  simp only [fullJoin,Equiv.apply_symm_apply]
  change (sectorPerm w h x,true) = (truePerm D y,true)
  rw [s]

/-- The two flags of an exact reversed pair are already paired across the
shared raw ray. Removing exact pairs leaves every other orbit intact. -/
theorem fullJoin_exact (h : RayUnique w) {x y : Corner D} (e : reverseEnds w x y) (b : Bool) :
    fullJoin w h (x,b) = (y,!b) := by
  cases b
  · exact exact_out w h e
  · have he := exact_out w h (x := y) (y := x) ⟨e.2.symm,e.1.symm⟩
    rw [← he,fullJoin_involutive]; rfl

end
end PolygonDissection.Research.EndpointGeometry
