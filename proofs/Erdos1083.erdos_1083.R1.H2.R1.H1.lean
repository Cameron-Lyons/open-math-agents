import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R1

-- Credit: @Cameron-Lyons
/-! Choosing a sufficiently large multiplier in @Oceanswave's reduction gives the real exponent. -/

open Filter

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H1 := by
  intro h d hd ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / ε) (d : ℝ))
  have hdm : d ≤ m := by
    exact_mod_cast (le_max_right (1 / ε) (d : ℝ)).trans hm.le
  have hεm : 1 < ε * (m : ℝ) := by
    have := (div_lt_iff₀ hε).mp ((le_max_left (1 / ε) (d : ℝ)).trans_lt hm)
    simpa [mul_comm] using this
  obtain ⟨N, hN⟩ := h d hd m hdm
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpow : 0 < ((m * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < m) (by omega : 0 < d)
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hpow).mp
  rw [← Real.rpow_mul (by positivity)]
  have he : (2 / (d : ℝ) - ε) * ((m * d : ℕ) : ℝ) ≤ ((2*m-d : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : d ≤ 2 * m)]
    push_cast
    calc
      (2 / (d : ℝ) - ε) * (m * d) = 2 * m - (ε * m) * d := by field_simp
      _ ≤ 2 * m - d := by linarith [mul_le_mul_of_nonneg_right hεm.le hdpos.le]
  apply (Real.rpow_le_rpow_of_exponent_le hn1 he).trans
  rw [Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast hN n (by omega)
