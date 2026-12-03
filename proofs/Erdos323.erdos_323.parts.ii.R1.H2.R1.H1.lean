import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1

-- Credit: @Cameron-Lyons
/-! The positive kth root of the assumed counting inequality in @Oceanswave's
reduction gives the uniform Big-O constant C^(1/k). -/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1 := by
  intro h k m hm hmk
  obtain ⟨C, X, _, hx⟩ := h k m hm hmk
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply IsBigO.of_bound ((C:ℝ) ^ (k:ℝ)⁻¹)
  filter_upwards [eventually_ge_atTop X] with x hX
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_natCast]
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hk).mp
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hk.ne',
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ hk.ne', Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast hx x hX
