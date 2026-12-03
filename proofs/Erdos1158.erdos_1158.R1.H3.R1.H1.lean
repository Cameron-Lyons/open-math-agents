import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1

-- Credit: @Cameron-Lyons
/-! The multiplier in @Oceanswave's reduction clears the reciprocal exponent and the epsilon loss. -/

open Filter

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H1 := by
  intro h t r ht hr htr ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  let m := j + 1
  let q := r ^ (t - 1)
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  have hq : 0 < (q : ℝ) := by dsimp [q]; positivity
  have hmε : 1 < ε * (m : ℝ) := (div_lt_iff₀ hm).mp (by simpa [m] using hj)
  have hinv : (r : ℝ) ^ (1 - (t : ℝ)) = (q : ℝ)⁻¹ := by
    have e : (1 : ℝ) - t = -((t-1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; ring
    rw [e, Real.rpow_neg (by positivity), Real.rpow_natCast]
    simp [q]
  obtain ⟨N, hN⟩ := h t r ht hr htr m (by dsimp [m]; omega)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [hinv]
  have hp : 0 < ((m*q : ℕ) : ℝ) := by push_cast; positivity
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp).mp
  rw [← Real.rpow_mul (by positivity)]
  have hi : (t : ℝ)*m*q ≤ ((t*m*q-m-q : ℕ) : ℝ) + m + q := by
    exact_mod_cast (show t*m*q ≤ (t*m*q-m-q) + m + q by omega)
  have he : ((t : ℝ) - (q : ℝ)⁻¹ - ε) * ((m*q : ℕ) : ℝ) =
      (t : ℝ)*m*q - m - ε*m*q := by push_cast; field_simp
  rw [he]
  apply (Real.rpow_le_rpow_of_exponent_le hn1 (show (t : ℝ)*m*q - m - ε*m*q ≤ ((t*m*q-m-q : ℕ) : ℝ) by
    linarith [mul_le_mul_of_nonneg_right hmε.le hq.le])).trans
  rw [Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast hN n (by omega)
