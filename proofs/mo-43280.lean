import OMAStatements.S_mo_43280
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_43280.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S M _ _ _ _ ρ ι _ s e h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [← map_mul, h1 i hi]
    · intro i hi j hj hij
      rw [← map_mul, h2 i hi j hj hij, map_zero]
    · rw [← map_sum, h3, map_one]
    · intro m
      rw [← Finset.sum_smul, ← map_sum, h3, map_one, one_smul]
  · intro H _ β B hB P hP_same hP_diff hcomm i v
    have h := congrFun (hcomm i (Pi.single i v)) (i + 1)
    rw [hB, hP_same, hP_diff i (i + 1) _ (by omega), Pi.single_eq_same] at h
    exact h
  · intro R _ deg₁ h
    refine ⟨?_, ?_⟩
    · rintro ⟨e₀, he⟩
      obtain ⟨k, hk⟩ := h e₀
      rw [he] at hk
      omega
    · intro x hx
      rw [hx]
      norm_num
  · intro a b p ha hb
    have h := Polynomial.sub_dvd_eval_sub a b p
    rwa [ha, hb, sub_zero] at h
  · rintro ⟨p, h2, h4⟩
    have h := Polynomial.sub_dvd_eval_sub 2 4 p
    rw [h2, h4, sub_zero] at h
    obtain ⟨c, hc⟩ := h
    omega
  · refine ⟨C (1/3) * (X - C 2) * (X - C 4), C (-1/2) * (X - C 1) * (X - C 4),
      C (1/6) * (X - C 1) * (X - C 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Polynomial.funext
      intro r
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one]
      ring
    all_goals (simp only [eval_mul, eval_sub, eval_C, eval_X]; norm_num)
