import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1

/-! Convert the bound on a first prime gap from its integer binary logarithm
scale to the real logarithm scale of the original reduction. -/

open Filter

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H1 := by
  intro bound C
  let M := ⌈C⌉₊
  obtain ⟨N, hN⟩ := bound M
  apply eventually_atTop.2
  refine ⟨max 1 N, ?_⟩
  intro n hn
  dsimp only
  intro hg he hnew hseen
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn' : N ≤ n := (le_max_right _ _).trans hn
  have hp : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hp.le
  rw [Real.log_pow] at hl
  have hl2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have len : Real.log n ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
    hl.trans (mul_le_of_le_one_right (by positivity) hl2)
  calc
    C * Real.log n ≤ (M : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_nonneg (by exact_mod_cast hn1))
    _ ≤ (M : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left len (by positivity)
    _ ≤ _ := by exact_mod_cast hN n hn' hg he hnew hseen
