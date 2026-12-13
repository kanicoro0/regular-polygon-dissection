import PolygonDissection.Research.RowGraph.HalfArcs

/-! # A narrow box cannot reach both supporting lines twice from a whole side -/
namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (square a) hexagon P Q f) (pos : 0 < a) (eq : 2*a^2 = 3*Real.sqrt 3)
    (three : Fintype.card K = 3)
variable {k : K} {i j : Fin 6}

open Tiling EndpointGeometry Finset

def high (a r : ℝ) : ℝ := if 0 < r then a else 0

theorem optimal {r x : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) :
    r*x ≤ r*high a r := by
  unfold high
  split
  · exact mul_le_mul_of_nonneg_left ha (by linarith)
  rw [mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx

theorem summit {r x : ℝ} (nr : r ≠ 0) (hx : 0 ≤ x) (ha : x ≤ a) (e : r*high a r ≤ r*x) :
    x = high a r :=
  mul_left_cancel₀ nr (le_antisymm (optimal hx ha) e)

def peak (a : ℝ) (v : Plane) := (high a v.1, high a v.2)

/-- A repeated contact at a supporting level excludes the unique
maximizer of the functional on the whole square. -/
theorem missing_peak {v : Plane} (u : v.1 ≠ 0) (t : v.2 ≠ 0)
    {R : Set Plane} (sub : R ⊆ square a) {c : ℝ}
    (bound : ∀ p ∈ R, dot v p ≤ c)
    (reach : ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ dot v p = c ∧ dot v q = c) :
    peak a v ∉ R := by
  intro m
  have w := bound _ m
  have unique (p) (hp : p ∈ R) (e : dot v p = c) : p = peak a v := by
    obtain ⟨l,r,b,d⟩ := sub hp
    have s := optimal (r := v.1) l r
    have k := optimal (r := v.2) b d
    dsimp only [peak,dot] at w e
    exact Prod.ext (summit u l r (by linarith only [w,e,k]))
      (summit t b d (by linarith only [w,e,s]))
  obtain ⟨p,hp,q,hq,ne,f,g⟩ := reach
  exact ne ((unique p hp f).trans (unique q hq g).symm)

theorem peaks_on_side {v : Plane} (u : v.1 ≠ 0) (t : v.2 ≠ 0)
    {R : Set Plane} (side : Base a R) : peak a v ∈ R ∨ peak a (-v) ∈ R := by
  obtain ⟨b,e,d⟩ := side
  obtain ⟨r,s,o,w⟩ := corners a
  have h : ((0,0) ∈ R ∨ (a,a) ∈ R) ∧ ((a,0) ∈ R ∨ (0,a) ∈ R) := by
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) b with rfl|rfl|rfl|rfl <;>
      simp only [show (0:Fin 4)+1 = 1 by decide,show (1:Fin 4)+1 = 2 by decide,
        show (2:Fin 4)+1 = 3 by decide,show (3:Fin 4)+1 = 0 by decide,r,s,o,w] at e d <;>
      exact ⟨by tauto,by tauto⟩
  rcases lt_or_gt_of_ne u with x|x <;> rcases lt_or_gt_of_ne t with y|y <;>
    simp only [peak,high,Prod.fst_neg,Prod.snd_neg,neg_pos] <;>
    split_ifs <;> first | linarith | exact h.1 | exact h.1.symm | exact h.2 | exact h.2.symm

theorem width (lim : a^2 < 3) (v : Plane) (norm : dot v v = 3)
    (p : x ∈ square a) (q : y ∈ square a) (gap : dot v x - dot v y = 3) : v.1 ≠ 0 ∧ v.2 ≠ 0 := by
  obtain ⟨d,e⟩ := fits p q
  dsimp only [dot,diff] at *
  constructor <;> intro h <;> rw [h] at norm gap
  · have n : v.2^2 = 3 := by nlinarith
    have s : v.2^2 * (x.2-y.2)^2 = 9 := by rw [← mul_pow,show v.2*(x.2-y.2)=3 by linarith];norm_num
    rw [n] at s
    linarith
  have n : v.1^2 = 3 := by nlinarith
  have s : v.1^2 * (x.1-y.1)^2 = 9 := by rw [← mul_pow,show v.1*(x.1-y.1)=3 by linarith];norm_num
  rw [n] at s
  linarith

def ExposedTwice (R : Set Plane) (g : Plane → ℝ) (c : ℝ) :=
  (∀ p ∈ R, g p ≤ c) ∧ ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ g p = c ∧ g q = c

theorem strip {R : Set Plane} (sub : R ⊆ square a) (side : Base a R) (lim : a^2 < 3)
    (v : Plane) (norm : dot v v = 3) (c : ℝ)
    (p : ExposedTwice R (fun x => dot v x + c) (3/2))
    (q : ExposedTwice R (fun x => -(dot v x + c)) (3/2)) : False := by
  obtain ⟨x,hx,y,hy,nx,b,h⟩ := p.2
  obtain ⟨z,hz,w,hw,nz,t,l⟩ := q.2
  obtain ⟨u,r⟩ := width lim v norm (sub hx) (sub hz) (by linarith)
  rcases peaks_on_side u r side with i|i
  · exact missing_peak u r sub (c := 3/2-c) (fun x m => by linarith [p.1 x m])
      ⟨x,hx,y,hy,nx,by linarith,by linarith⟩ i
  have f (x) : dot (-v) x = -dot v x := by simp [dot];ring
  exact missing_peak (v := -v) (neg_ne_zero.mpr u) (neg_ne_zero.mpr r) sub (c := 3/2+c)
    (fun x m => by rw [f];linarith [q.1 x m])
    ⟨z,hz,w,hw,nz,by rw [f];linarith,by rw [f];linarith⟩ i

theorem pull (g : RigidMotion) (n : Plane) :
    ∃ v : Plane, dot v v = dot n n ∧
    ∀ x, dot n (g.toEquiv x) = dot v x + dot n (g.toEquiv 0) := by
  obtain ⟨u,h⟩ := g.toEquiv.surjective n
  obtain ⟨t,z⟩ := g.toEquiv.surjective 0
  refine ⟨diff u t,?_,?_⟩
  · rw [← rigid_dot g,h,z]
    simp [dot,diff]
  intro x
  have d := rigid_dot g u x t
  have e := rigid_dot g u 0 t
  rw [h,z] at d e
  dsimp [dot,diff] at d e ⊢
  linarith

theorem transfer {R S : Set Plane} (g : RigidMotion) (e : g.toEquiv '' R = S)
    {p : Plane → ℝ} {c : ℝ} (h : ExposedTwice S p c) :
    ExposedTwice R (fun x => p (g.toEquiv x)) c := by
  rw [← e] at h
  obtain ⟨b,u,⟨x,hx,rfl⟩,v,⟨y,hy,rfl⟩,n,f,t⟩ := h
  exact ⟨fun x m => b _ ⟨x,m,rfl⟩,x,hx,y,hy,fun a => n (congrArg _ a),f,t⟩

end
end PolygonDissection.Research.RowGraph.SquareHex
