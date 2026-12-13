import PolygonDissection.CellKernelIntervals
import PolygonDissection.CellKernelMarking
import PolygonDissection.LeafRigidCorners
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! Mod-two coarse boundary cancellation on the existing actual
retained intervals. Independent of selected true-start enumeration,
finite source tables, leaf partners, and exact overlap. Unbuilt. -/
namespace PolygonDissection.CellBoundaryChain
open AffineSectorTransport GeometricSubdivision
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelIntervals
open scoped BigOperators
noncomputable section
open scoped Classical

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
variable (D : Data n v s Q) (K : Plane → Prop)
variable (hhit : ∀ i, ∃ b : FaceCell (s i), K (D.start ⟨i,b⟩))
variable (hdeg : ∀ d, ¬ K (D.start d) → degree D (D.start d)=2)

include hdeg in
/-- The endpoint of a retained interval is the start of its actual
reverse. The reverse's endpoint is the original start. This uses
the already established first-return reversal, not a chord. -/
theorem reverse_endpoints (a : Retained D K) :
    D.start (kernelTwin D K hhit a).val =
      D.finish (intervalLast D K hhit a.val) ∧
    D.finish (intervalLast D K hhit (kernelTwin D K hhit a).val) =
      D.start a.val := by
  have h (x : Retained D K) :
      D.start (kernelTwin D K hhit x).val =
        D.finish (intervalLast D K hhit x.val) :=
    (D.twin_reverse (intervalLast D K hhit x.val)).1
  refine ⟨h a,?_⟩
  rw [← h, kernelTwin_involutive D K hhit hdeg a]

variable {X : Type*} (key : Plane → X) (w : X → X → ZMod 2)
variable (hw : ∀ x y, w x y=w y x)

def intervalWeight (a : Retained D K) : ZMod 2 :=
  w (key (D.start a.val)) (key (D.finish (intervalLast D K hhit a.val)))

include hdeg hw in
theorem reverse_weight (a : Retained D K) :
    intervalWeight D K hhit key w (kernelTwin D K hhit a) =
      intervalWeight D K hhit key w a := by
  obtain ⟨h1,h2⟩ := reverse_endpoints D K hhit hdeg a
  unfold intervalWeight
  rw [h1,h2,hw]

include hdeg hw in
/-- All retained intervals cancel in pairs, INCLUDING repeated
endpoint keys. Restricting to real owners leaves exactly the
exterior chain. The real owner on the reverse is not selected
or enumerated by a true-start map. -/
theorem real_eq_exterior [Fintype (Retained D K)] :
    (∑ a : Retained D K, if a.val.1=none then 0 else
      intervalWeight D K hhit key w a) =
    (∑ a : Retained D K, if a.val.1=none then
      intervalWeight D K hhit key w a else 0) := by
  classical
  let W := intervalWeight D K hhit key w
  have hzero (x : ZMod 2) : x+x=0 := by
    have ht : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, ht, zero_mul]
  have hall : (∑ a : Retained D K, W a)=0 := by
    apply Finset.sum_involution (fun a _ => kernelTwin D K hhit a)
    · intro a _
      rw [show W (kernelTwin D K hhit a)=W a from reverse_weight D K hhit hdeg key w hw a]
      exact hzero _
    · intro a _ _
      intro h
      exact kernelTwin_other D K hhit a (congrArg (fun x : Retained D K => x.val.1) h)
    · intro a _
      exact Finset.mem_univ _
    · intro a _
      exact kernelTwin_involutive D K hhit hdeg a
  have hsplit :
      (∑ a : Retained D K, if a.val.1=none then 0 else W a) +
      (∑ a : Retained D K, if a.val.1=none then W a else 0)=0 := by
    rw [← Finset.sum_add_distrib]
    convert hall using 1
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  change (∑ a : Retained D K, if a.val.1=none then 0 else W a) =
    (∑ a : Retained D K, if a.val.1=none then W a else 0)
  let x := ∑ a, if a.val.1=none then 0 else W a
  let y := ∑ a, if a.val.1=none then W a else 0
  change x = y
  have hxy : x+y=0 := hsplit
  calc
    x = x+(y+y) := by rw [hzero y, add_zero]
    _ = (x+y)+y := (add_assoc x y y).symm
    _ = y := by rw [hxy, zero_add]



section Augmented
open CellKernelMarking LeafRigidCorners

/-- Extend the already used geometric retained predicate by actual
real true corners. There is no new enumeration or numbering. -/
def augmented (corners : Finset Plane) (p : Plane) : Prop :=
  keep D corners p ∨ ∃ d : Occurrence n s, D.start d=p ∧
    d.1≠none ∧ trueCorner (Q d.1) p

theorem augmented_degree_two (corners : Finset Plane) (d : Occurrence n s)
    (h : ¬ augmented D corners (D.start d)) :
    degree D (D.start d)=2 :=
  keep_degree_two D corners d (fun h' => h (Or.inl h'))

theorem augmented_hits (corners : Finset Plane)
    (h : ∀ i, ∃ b : FaceCell (s i), keep D corners (D.start ⟨i,b⟩)) :
    ∀ i, ∃ b : FaceCell (s i), augmented D corners (D.start ⟨i,b⟩) := by
  intro i
  obtain ⟨b,hb⟩ := h i
  exact ⟨b,Or.inl hb⟩

theorem augmented_true (corners : Finset Plane) (d : Occurrence n s)
    (hr : d.1≠none) (ht : trueCorner (Q d.1) (D.start d)) :
    augmented D corners (D.start d) :=
  Or.inr ⟨d,rfl,hr,ht⟩

end Augmented

section Corrections
variable {X' : Type*} (W : X' → X' → ZMod 2)

theorem double_zero (x : ZMod 2) : x+x=0 := by
  have ht : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, ht, zero_mul]

def correction (a b c : X') : ZMod 2 := W a b+W b c+W a c

/-- One removal is a local three-point correction. The other side
of a straight run has the middle stop; count both sides. -/
theorem one_flat (a b c : X') :
    W a c+(W a b+W b c)=correction W a b c := by
  unfold correction
  abel

/-- Two flat points on the same side: after deleting b, the
neighbors of c are a and d. The canceled diagonal is a,c. -/
theorem two_flats_same (a b c d : X') :
    W a d+(W a b+W b c+W c d)=
      correction W a b c+correction W a c d := by
  unfold correction
  calc
    _ = W a d+(W a b+W b c+W c d)+(W a c+W a c) := by
      rw [double_zero,add_zero]
    _ = _ := by abel

/-- On opposite sides the two individual corrections retain their
original neighbors. The common middle interval cancels. -/
theorem two_flats_opposite (a b c d : X') :
    (W a c+W c d)+(W a b+W b d)=
      correction W a b c+correction W b c d := by
  unfold correction
  calc
    _ = (W a c+W c d)+(W a b+W b d)+(W b c+W b c) := by
      rw [double_zero,add_zero]
    _ = _ := by abel

end Corrections


section PermutationCorrection
variable {H X' : Type*} [Fintype H]
    (next : Equiv.Perm H) (point finish : H → X')
    (stop : H → Bool) (W : X' → X' → ZMod 2)

/-- Face order need not be enumerated. At a retained dart, finish is
the first owner-true stop strictly ahead (or next exterior stop).
The two local laws are enough for the total correction.
This uses the actual face successor permutation, not a leaf matching. -/
theorem correction_by_successor
    (hstop : ∀ a, stop (next a)=true → finish a=point (next a))
    (hflat : ∀ a, stop (next a)=false → finish a=finish (next a)) :
    (∑ a, if stop a then W (point a) (finish a) else 0) =
      (∑ a, W (point a) (point (next a))) +
      (∑ a, if stop (next a) then 0 else
        correction W (point a) (point (next a)) (finish (next a))) := by
  classical
  let G : H → ZMod 2 := fun a => W (point a) (finish a)
  let A : H → ZMod 2 := fun a => W (point a) (point (next a))
  let B : H → ZMod 2 := fun a => if stop a then G a else 0
  let F : H → ZMod 2 := fun a => if stop a then 0 else G a
  let C : H → ZMod 2 := fun a => if stop (next a) then 0 else
    correction W (point a) (point (next a)) (finish (next a))
  have hloc (a : H) : A a+C a=G a+F (next a) := by
    cases hs : stop (next a)
    · have he := hflat a hs
      simp only [A,C,G,F,hs,Bool.false_eq_true,if_false,correction,he]
      calc
        _ = (W (point a) (point (next a))+W (point a) (point (next a)))+
          (W (point (next a)) (finish (next a))+W (point a) (finish (next a))) := by abel
        _ = _ := by rw [double_zero,zero_add]; abel
    · simp only [A,C,G,F,hs,if_true,hstop a hs,add_zero]
  have hsplit (a : H) : G a=B a+F a := by
    cases hs : stop a <;> simp [B,F,hs]
  have hsum : (∑ a, A a)+(∑ a, C a)=(∑ a, G a)+(∑ a, F (next a)) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hloc a)
  rw [Equiv.sum_comp next F] at hsum
  have hg : (∑ a, G a)=(∑ a, B a)+(∑ a, F a) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hsplit a)
  rw [hg,add_assoc,double_zero,add_zero] at hsum
  exact hsum.symm


/-- With at most two flat retained occurrences per placement the
next true stop is at distance at most three in the face permutation.
No enumeration of a full true or retained cycle is needed. -/
def shortFinish (a : H) : X' :=
  if stop (next a) then point (next a)
  else if stop (next (next a)) then point (next (next a))
  else point (next (next (next a)))

theorem shortFinish_stop (a : H) (h : stop (next a)=true) :
    shortFinish next point stop a=point (next a) := by
  simp [shortFinish,h]

theorem shortFinish_flat
    (hthree : ∀ a, stop (next a)=false → stop (next (next a))=false →
      stop (next (next (next a)))=true)
    (a : H) (h : stop (next a)=false) :
    shortFinish next point stop a=shortFinish next point stop (next a) := by
  cases h' : stop (next (next a))
  · simp [shortFinish,h,h',hthree a h h']
  · simp [shortFinish,h,h']

theorem shortFinish_correction
    (hthree : ∀ a, stop (next a)=false → stop (next (next a))=false →
      stop (next (next (next a)))=true) :
    (∑ a, if stop a then W (point a) (shortFinish next point stop a) else 0) =
      (∑ a, W (point a) (point (next a))) +
      (∑ a, if stop (next a) then 0 else
        correction W (point a) (point (next a))
          (shortFinish next point stop (next a))) :=
  correction_by_successor next point (shortFinish next point stop) stop W
    (shortFinish_stop next point stop)
    (shortFinish_flat next point stop hthree)


/-- Index the correction by the flat retained occurrence itself.
There is one term for each F passing owner, not one term per
selected true edge. The predecessor is the actual incoming
retained interval, and the far endpoint is the next true stop. -/
theorem correction_at_flat
    (hthree : ∀ a, stop (next a)=false → stop (next (next a))=false →
      stop (next (next (next a)))=true) :
    (∑ a, if stop a then W (point a) (shortFinish next point stop a) else 0) =
      (∑ a, W (point a) (point (next a))) +
      (∑ a, if stop a then 0 else correction W (point (next.symm a))
        (point a) (shortFinish next point stop a)) := by
  let C : H → ZMod 2 := fun a => if stop a then 0 else
    correction W (point (next.symm a)) (point a) (shortFinish next point stop a)
  have h : (∑ a, if stop (next a) then 0 else
      correction W (point a) (point (next a))
        (shortFinish next point stop (next a))) = ∑ a, C a := by
    calc
      _ = ∑ a, C (next a) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [C,Equiv.symm_apply_apply]
      _ = _ := Equiv.sum_comp next C
  rw [shortFinish_correction next point stop W hthree,h]

end PermutationCorrection

end
end PolygonDissection.CellBoundaryChain

#print axioms PolygonDissection.CellBoundaryChain.real_eq_exterior
#print axioms PolygonDissection.CellBoundaryChain.correction_at_flat
