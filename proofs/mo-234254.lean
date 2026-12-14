import OMAStatements.S_mo_234254
import Mathlib

open OMA.S_mo_234254 MvPolynomial

namespace OMA234254

def idx (i : Fin 7) : Fin 9 := ⟨i.val + 2, by have := i.isLt; omega⟩

theorem idx_spec (j : Fin 9) (hj : 2 ≤ j.val) :
    idx ⟨j.val - 2, by have := j.isLt; omega⟩ = j :=
  Fin.ext (by show j.val - 2 + 2 = j.val; omega)

noncomputable def F : Equation → MvPolynomial (Fin 9) ℂ
  | .linear => X 2
  | .quadratic i => X (idx i) ^ 2
  | .cubic i =>
      if i = 0 then (X 0 + X 1 - 1) + X 2 ^ 3
      else if i = 1 then X 0 * X 1 + X 2 ^ 3 else X 2 ^ 3
  | .quartic _ => X 2 ^ 4

noncomputable def p : Fin 9 → ℂ := fun i => if i = 0 then 1 else 0

theorem deg_aux (q : MvPolynomial (Fin 9) ℂ) (n : ℕ) (h : q.totalDegree < n) :
    (q + X 2 ^ n).totalDegree = n := by
  have h' : q.totalDegree < (X (2 : Fin 9) ^ n : MvPolynomial (Fin 9) ℂ).totalDegree := by
    rw [totalDegree_X_pow]
    exact h
  rw [totalDegree_add_eq_right_of_totalDegree_lt h', totalDegree_X_pow]

theorem deg_lin : (X 0 + X 1 - 1 : MvPolynomial (Fin 9) ℂ).totalDegree < 3 := by
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 9) ℂ).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
    simp
  have h2 := totalDegree_sub (X 0 + X 1 : MvPolynomial (Fin 9) ℂ) 1
  rw [totalDegree_one] at h2
  have h3 : max (X 0 + X 1 : MvPolynomial (Fin 9) ℂ).totalDegree 0 ≤ 1 :=
    max_le h1 (by norm_num)
  exact lt_of_le_of_lt (h2.trans h3) (by norm_num)

theorem deg_mul : (X 0 * X 1 : MvPolynomial (Fin 9) ℂ).totalDegree < 3 := by
  refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
  rw [totalDegree_X, totalDegree_X]
  norm_num

theorem hcase (i : Fin 9) : i = 0 ∨ i = 1 ∨ 2 ≤ i.val := by
  have := i.isLt
  by_cases h0 : i.val = 0
  · left
    exact Fin.ext h0
  by_cases h1 : i.val = 1
  · right
    left
    exact Fin.ext h1
  · right
    right
    omega

theorem ne_zero_of_two_le (i : Fin 9) (hi : 2 ≤ i.val) : i ≠ 0 := by
  rintro rfl
  simp at hi

theorem ne_one_of_two_le (i : Fin 9) (hi : 2 ≤ i.val) : i ≠ 1 := by
  rintro rfl
  simp at hi

theorem zeros_iff (y : Fin 9 → ℂ) :
    (∀ e, eval y (F e) = 0) ↔
      (y 0 + y 1 = 1 ∧ y 0 * y 1 = 0 ∧ ∀ j : Fin 9, 2 ≤ j.val → y j = 0) := by
  constructor
  · intro hy
    have h2 : y 2 = 0 := by
      have h := hy .linear
      simpa only [F, eval_X] using h
    have h3 : ∀ j : Fin 9, 2 ≤ j.val → y j = 0 := by
      intro j hj
      have h := hy (.quadratic ⟨j.val - 2, by have := j.isLt; omega⟩)
      simp only [F, map_pow, eval_X] at h
      rw [idx_spec j hj] at h
      exact (pow_eq_zero_iff (by norm_num)).mp h
    have hF0 : F (.cubic 0) = (X 0 + X 1 - 1) + X 2 ^ 3 := by simp [F]
    have hF1 : F (.cubic 1) = X 0 * X 1 + X 2 ^ 3 := by simp [F]
    have hc0 := hy (.cubic 0)
    have hc1 := hy (.cubic 1)
    rw [hF0] at hc0
    rw [hF1] at hc1
    simp only [map_add, map_sub, map_mul, map_pow, map_one, eval_X] at hc0 hc1
    rw [h2] at hc0 hc1
    refine ⟨?_, ?_, h3⟩
    · linear_combination hc0
    · linear_combination hc1
  · rintro ⟨h1, h2, h3⟩ e
    have hy2 : y 2 = 0 := h3 2 (by decide)
    cases e with
    | linear =>
      simp only [F, eval_X]
      exact hy2
    | quadratic i =>
      simp only [F, map_pow, eval_X]
      have hi : y (idx i) = 0 := h3 (idx i) (by show 2 ≤ i.val + 2; omega)
      rw [hi]
      norm_num
    | cubic i =>
      simp only [F]
      split_ifs
      · simp only [map_add, map_sub, map_mul, map_pow, map_one, eval_X]
        rw [hy2]
        linear_combination h1
      · simp only [map_add, map_sub, map_mul, map_pow, map_one, eval_X]
        rw [hy2]
        linear_combination h2
      · simp only [map_pow, eval_X]
        rw [hy2]
        norm_num
    | quartic i =>
      simp only [F, map_pow, eval_X]
      rw [hy2]
      norm_num

end OMA234254

open OMA234254 in
theorem OMA.solution : type_of% @OMA.S_mo_234254.main := by
  refine ⟨F, p, ?_, ?_, ?_, ?_⟩
  · intro e
    cases e with
    | linear =>
      simp only [F, degree]
      exact totalDegree_X _
    | quadratic i =>
      simp only [F, degree]
      exact totalDegree_X_pow _ 2
    | cubic i =>
      simp only [F, degree]
      split_ifs
      · exact deg_aux _ 3 deg_lin
      · exact deg_aux _ 3 deg_mul
      · exact totalDegree_X_pow _ 3
    | quartic i =>
      simp only [F, degree]
      exact totalDegree_X_pow _ 4
  · intro h
    have h0 := congrFun h 0
    simp [p] at h0
  · ext x
    simp only [zeros, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [zeros_iff]
    constructor
    · rintro ⟨c1, c2, c3⟩
      rcases mul_eq_zero.mp c2 with hx0 | hx1
      · right
        have hx1 : x 1 = 1 := by linear_combination c1 - hx0
        funext i
        rcases hcase i with rfl | rfl | hi
        · rw [hx0]
          simp [p]
        · rw [hx1]
          simp [p]
        · have h0 := ne_zero_of_two_le i hi
          have h1 := ne_one_of_two_le i hi
          rw [c3 i hi]
          simp [p, Equiv.swap_apply_of_ne_of_ne h0 h1, h0]
      · left
        have hx0 : x 0 = 1 := by linear_combination c1 - hx1
        funext i
        rcases hcase i with rfl | rfl | hi
        · rw [hx0]
          simp [p]
        · rw [hx1]
          simp [p]
        · have h0 := ne_zero_of_two_le i hi
          rw [c3 i hi]
          simp [p, h0]
    · rintro (rfl | rfl)
      · refine ⟨by simp [p], by simp [p], ?_⟩
        intro j hj
        have h0 := ne_zero_of_two_le j hj
        simp [p, h0]
      · refine ⟨by simp [p], by simp [p], ?_⟩
        intro j hj
        have h0 := ne_zero_of_two_le j hj
        have h1 := ne_one_of_two_le j hj
        simp [p, Equiv.swap_apply_of_ne_of_ne h0 h1, h0]
  · intro a
    constructor
    · show ∀ e, eval a (F e) = (1 - 0) * eval a (F e)
      intro e
      simp
    · intro ha t ht0 ht1
      refine Set.subset_empty_iff.mp (fun x hx => ?_)
      have hx' : ∀ e, eval x (F e) = (1 - t) * eval a (F e) := hx
      have h1 := hx' .linear
      have h2 := hx' (.quadratic 0)
      simp only [F, map_pow, eval_X] at h1 h2
      have hi : idx 0 = 2 := rfl
      rw [hi, h1] at h2
      have h3 : t * (1 - t) * (a 2) ^ 2 = 0 := by linear_combination (-1 : ℂ) * h2
      rcases mul_eq_zero.mp h3 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h ht0
        · exact absurd (sub_eq_zero.mp h).symm ht1
      · exact absurd ((pow_eq_zero_iff (by norm_num)).mp h) ha
