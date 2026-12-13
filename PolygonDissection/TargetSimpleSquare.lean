import PolygonDissection.ProblemStatement
import Mathlib.Tactic.FinCases

namespace PolygonDissection.TargetSimpleSquare
open Set ProblemStatement

private theorem horizontal (y : ℝ) :
    segment ℝ ((0 : ℝ), y) (1, y) = Icc (0 : ℝ) 1 ×ˢ {y} := by
  have he (t : ℝ) : (1-t) • ((0 : ℝ), y) + t • ((1 : ℝ), y) = (t,y) := by
    apply Prod.ext <;> simp [Prod.smul_mk] <;> ring
  rw [segment_eq_image]
  ext p
  simp only [he, mem_image, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨ht,rfl⟩
  · exact fun h => ⟨p.1,h.1,Prod.ext rfl h.2.symm⟩

private theorem vertical (x : ℝ) :
    segment ℝ (x, (0 : ℝ)) (x, 1) = {x} ×ˢ Icc (0 : ℝ) 1 := by
  have he (t : ℝ) : (1-t) • (x, (0 : ℝ)) + t • (x, (1 : ℝ)) = (x,t) := by
    apply Prod.ext <;> simp [Prod.smul_mk] <;> ring
  rw [segment_eq_image]
  ext p
  simp only [he, mem_image, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨rfl,ht⟩
  · exact fun h => ⟨p.2,h.2,Prod.ext h.1.symm rfl⟩

def corners : Fin 4 → Plane := ![(0,0),(1,0),(1,1),(0,1)]

private def sides : Fin 4 → Set Plane :=
  ![Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}, {(1 : ℝ)} ×ˢ Icc (0 : ℝ) 1,
    Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}, {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1]

private theorem edge_eq (i : Fin 4) : edge corners i = sides i := by
  fin_cases i
  · exact horizontal 0
  · exact vertical 1
  · change segment ℝ ((1 : ℝ),(1 : ℝ)) (0,1) = _
    rw [segment_symm]
    exact horizontal 1
  · change segment ℝ ((0 : ℝ),(1 : ℝ)) (0,0) = _
    rw [segment_symm]
    exact vertical 0

theorem square_eq_prod : square 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext p
  simp only [square, mem_setOf_eq, mem_prod, mem_Icc]
  tauto

private theorem frontier_eq : frontier (square 1) = ⋃ i, sides i := by
  rw [square_eq_prod, frontier_prod_eq, frontier_Icc (by norm_num), isClosed_Icc.closure_eq]
  ext p
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_iUnion]
  constructor
  · rintro (⟨hx,hy|hy⟩ | ⟨hx|hx,hy⟩)
    · exact ⟨0,hx,hy⟩
    · exact ⟨2,hx,hy⟩
    · exact ⟨3,hx,hy⟩
    · exact ⟨1,hx,hy⟩
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl ⟨hi.1,Or.inl hi.2⟩
    · exact Or.inr ⟨Or.inr hi.1,hi.2⟩
    · exact Or.inl ⟨hi.1,Or.inr hi.2⟩
    · exact Or.inr ⟨Or.inl hi.1,hi.2⟩

theorem simple_unit_square : SimplePolygon (square 1) := by
  have hc : IsCompact (square 1) := by
    rw [square_eq_prod]
    exact isCompact_Icc.prod isCompact_Icc
  refine ⟨hc, ?_, 4, by decide, corners, ?_, ?_, ?_⟩
  · rw [square_eq_prod, interior_prod_eq, interior_Icc]
    exact ⟨(1/2,1/2),by norm_num⟩
  · intro i j h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases i <;> fin_cases j <;> norm_num [corners, Prod.mk.injEq] at h1 h2 ⊢
  · simpa only [edge_eq] using frontier_eq
  · intro i j hne p hp
    rw [edge_eq,edge_eq] at hp
    obtain ⟨x,y⟩ := p
    fin_cases i <;> fin_cases j <;>
      norm_num [sides, corners, next, mem_inter_iff, mem_prod, mem_singleton_iff,
        Prod.mk.injEq] at hne hp ⊢ <;>
      aesop

end PolygonDissection.TargetSimpleSquare

#print axioms PolygonDissection.TargetSimpleSquare.simple_unit_square
