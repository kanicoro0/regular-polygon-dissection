import Mathlib

/-! Algebra of oriented edge sums. Draft against mathlib v4.19.0;
no geometric validity assumptions on the specialized coordinates.
Standalone until checked by Lean. -/

namespace PolygonDissection.OrientedArea

variable {K : Type*} [Field K]

abbrev Point (K : Type*) := K × K

def wedge (p q : Point K) : K := p.1 * q.2 - p.2 * q.1

def along (p d : Point K) (t : K) : Point K :=
  (p.1 + t * d.1, p.2 + t * d.2)

def delta (p q : Point K) : Point K := (p.1 - q.1, p.2 - q.2)

def linear (a b c d : K) (p : Point K) : Point K :=
  (a*p.1 + b*p.2, c*p.1 + d*p.2)

def affine (a b c d : K) (h p : Point K) : Point K :=
  (a*p.1 + b*p.2 + h.1, c*p.1 + d*p.2 + h.2)

theorem wedge_swap (p q : Point K) : wedge q p = -wedge p q := by
  unfold wedge
  ring

theorem wedge_self (p : Point K) : wedge p p = 0 := by
  unfold wedge
  ring

theorem insert_difference (p z q : Point K) :
    wedge p z + wedge z q - wedge p q = wedge (delta z p) (delta q p) := by
  unfold wedge delta
  ring

/-- A nonzero direction and a zero determinant imply scalar proportionality.
The point difference itself may be zero. -/
theorem along_exists (p d z : Point K) (hd : d.1 ≠ 0 ∨ d.2 ≠ 0)
    (hz : wedge d (delta z p) = 0) : ∃ t : K, z = along p d t := by
  change d.1 * (z.2 - p.2) - d.2 * (z.1 - p.1) = 0 at hz
  rcases hd with hx | hy
  · refine ⟨(z.1-p.1)/d.1, ?_⟩
    apply Prod.ext
    · change z.1 = p.1 + ((z.1-p.1)/d.1)*d.1
      field_simp
      <;> ring
    · change z.2 = p.2 + ((z.1-p.1)/d.1)*d.2
      field_simp
      <;> linear_combination hz
  · refine ⟨(z.2-p.2)/d.2, ?_⟩
    apply Prod.ext
    · change z.1 = p.1 + ((z.2-p.2)/d.2)*d.1
      field_simp
      <;> linear_combination -hz
    · change z.2 = p.2 + ((z.2-p.2)/d.2)*d.2
      field_simp
      <;> ring

theorem wedge_along (p d : Point K) (s t : K) :
    wedge (along p d s) (along p d t) = (t-s)*wedge p d := by
  unfold wedge along
  ring

/-- The endpoints are explicit; the list contains intermediate points.
In particular a closed chain is represented by identical endpoints. -/
def chain (p : Point K) : List (Point K) → Point K → K
  | [], q => wedge p q
  | z :: zs, q => wedge p z + chain z zs q

theorem chain_split (p q r : Point K) (xs ys : List (Point K)) :
    chain p (xs ++ q :: ys) r = chain p xs q + chain q ys r := by
  induction xs generalizing p with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.cons_append, chain]
    rw [ih]
    ring

/-- Any number of intermediate points on a common affine line may be
removed, even if the two endpoints coincide or the parameters are unordered. -/
theorem chain_along (p d : Point K) (s t : K) (ts : List K) :
    chain (along p d s) (ts.map (along p d)) (along p d t) =
      wedge (along p d s) (along p d t) := by
  induction ts generalizing s with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, chain]
    rw [ih]
    simp only [wedge_along]
    ring

theorem wedge_affine (a b c d : K) (h p q : Point K) :
    wedge (affine a b c d h p) (affine a b c d h q) =
      (a*d-b*c)*wedge p q +
        wedge h (linear a b c d q) - wedge h (linear a b c d p) := by
  unfold wedge affine linear
  ring

/-- The translation correction telescopes along any finite path. -/
theorem chain_affine (a b c d : K) (h p q : Point K) (xs : List (Point K)) :
    chain (affine a b c d h p) (xs.map (affine a b c d h))
      (affine a b c d h q) =
      (a*d-b*c)*chain p xs q +
        wedge h (linear a b c d q) - wedge h (linear a b c d p) := by
  induction xs generalizing p with
  | nil => exact wedge_affine a b c d h p q
  | cons z zs ih =>
    simp only [List.map_cons, chain]
    rw [wedge_affine, ih]
    ring

theorem closed_chain_affine (a b c d : K) (h p : Point K)
    (xs : List (Point K)) :
    chain (affine a b c d h p) (xs.map (affine a b c d h))
      (affine a b c d h p) = (a*d-b*c)*chain p xs p := by
  rw [chain_affine]
  ring

theorem chain_reverse (p q : Point K) (xs : List (Point K)) :
    chain q xs.reverse p = -chain p xs q := by
  induction xs generalizing p q with
  | nil => exact wedge_swap p q
  | cons z zs ih =>
    rw [List.reverse_cons]
    change chain q (zs.reverse ++ z :: []) p = -chain p (z :: zs) q
    rw [chain_split]
    simp only [chain]
    rw [ih (p := z) (q := q), wedge_swap p z]
    ring

/-- Reflection reverses the boundary order as well as the determinant. -/
theorem closed_chain_reflection (a b c d : K) (h p : Point K)
    (xs : List (Point K)) (hd : a*d-b*c = -1) :
    chain (affine a b c d h p) (xs.map (affine a b c d h)).reverse
      (affine a b c d h p) = chain p xs p := by
  rw [chain_reverse, closed_chain_affine, hd]
  ring

abbrev Edge (K : Type*) := Point K × Point K

def edges (p : Point K) : List (Point K) → Point K → List (Edge K)
  | [], q => [(p,q)]
  | z :: zs, q => (p,z) :: edges z zs q

def edgeSum (es : List (Edge K)) : K :=
  (es.map (fun e => wedge e.1 e.2)).sum

theorem edgeSum_edges (p q : Point K) (xs : List (Point K)) :
    edgeSum (edges p xs q) = chain p xs q := by
  induction xs generalizing p with
  | nil => simp [edges, edgeSum, chain]
  | cons z zs ih =>
    simp only [edges, edgeSum, List.map_cons, List.sum_cons, chain]
    exact congrArg (fun a => wedge p z + a) (ih z)

theorem edgeSum_append (es fs : List (Edge K)) :
    edgeSum (es ++ fs) = edgeSum es + edgeSum fs := by
  simp [edgeSum, List.map_append, List.sum_append]

theorem edgeSum_perm {es fs : List (Edge K)} (hp : es.Perm fs) :
    edgeSum es = edgeSum fs := by
  exact (hp.map (fun e => wedge e.1 e.2)).sum_eq

/-- Each internal edge occurrence has its own opposite occurrence. -/
def paired : List (Edge K) → List (Edge K)
  | [] => []
  | e :: es => e :: (e.2,e.1) :: paired es

theorem edgeSum_paired (es : List (Edge K)) : edgeSum (paired es) = 0 := by
  induction es with
  | nil => simp [paired, edgeSum]
  | cons e es ih =>
    change wedge e.1 e.2 + (wedge e.2 e.1 + edgeSum (paired es)) = 0
    rw [ih, wedge_swap e.1 e.2]
    ring

/-- Oriented edge multiset identity supplies the subdivision area identity.
No embedding, noncrossing, positive length, or area measure is needed. -/
theorem partition_identity (parts outer internal : List (Edge K))
    (hp : parts.Perm (outer ++ paired internal)) :
    edgeSum parts = edgeSum outer := by
  rw [edgeSum_perm hp, edgeSum_append, edgeSum_paired, add_zero]

end PolygonDissection.OrientedArea
