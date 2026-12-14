import OMAStatements.S_mo_297232
import Mathlib

open OMA.S_mo_297232 in
/-- Every part is a finite computation in integer coordinates: the ring identities hold
coordinatewise, the Schubert products are evaluated directly, a linear form vanishing on the
six coordinate points of the quadric has all coefficients zero, and the two points
`(1,1,0,0,1,1)` and `(1,-1,0,0,-1,1)` are the required non-proportional solutions. -/
theorem OMA.solution : type_of% @OMA.S_mo_297232.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨x0, x1, x2, x11, x21, x22⟩ := x
    obtain ⟨y0, y1, y2, y11, y21, y22⟩ := y
    obtain ⟨z0, z1, z2, z11, z21, z22⟩ := z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [ChowGr24.add, ChowGr24.mul, schub1, ChowGr24.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  · intro c hc
    have h1 := hc ⟨1, 0, 0, 0, 0, 0⟩ (by simp [pluckerQuadric])
    have h2 := hc ⟨0, 1, 0, 0, 0, 0⟩ (by simp [pluckerQuadric])
    have h3 := hc ⟨0, 0, 1, 0, 0, 0⟩ (by simp [pluckerQuadric])
    have h4 := hc ⟨0, 0, 0, 1, 0, 0⟩ (by simp [pluckerQuadric])
    have h5 := hc ⟨0, 0, 0, 0, 1, 0⟩ (by simp [pluckerQuadric])
    have h6 := hc ⟨0, 0, 0, 0, 0, 1⟩ (by simp [pluckerQuadric])
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
    simp [linearForm] at h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6]
  · refine ⟨⟨1, 1, 0, 0, 1, 1⟩, ⟨1, -1, 0, 0, -1, 1⟩, by simp [pluckerQuadric],
      by simp [pluckerQuadric], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro h
      simp at h
    · intro h
      simp at h
    · intro a b ha hb h
      simp only [PluckerVec.mk.injEq] at h
      obtain ⟨h1, h2, -⟩ := h
      exact ha (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p h1 h2 h3
      simp [pluckerQuadric, h1, h2, h3]
    · intro p h1 h2 h3
      simp [pluckerQuadric, h1, h2, h3]
    · intro p h1 h2 h3 h4 h5 h6
      obtain ⟨a, b, c, d, e, f⟩ := p
      simp only [PluckerVec.mk.injEq]
      exact ⟨h4, h5, h6, h1, h2, h3⟩
    · intro h
      have h2 := congrArg ChowGr24.c2 h
      revert h2
      decide
    · intro h
      have h2 := congrArg ChowGr24.c11 h
      revert h2
      decide
