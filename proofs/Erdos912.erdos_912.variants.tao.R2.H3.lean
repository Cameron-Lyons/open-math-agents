import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2

/-!
# Real-analytic squeeze for Tao's variant of Erdős Problem 912

We prove hypothesis `H3` of reduction `Erdos912.erdos_912.variants.tao.R2`: if for every
`ε > 0` we eventually have `(√(2π) - ε) * (n / log n)^(1/2) ≤ h n ≤ (√(2π) + ε) * (n / log n)^(1/2)`,
then `h n ~ √(2π) * (n / log n)^(1/2)` as `n → ∞`.

For any `c > 0`, instantiating the one-sided bounds at `ε = c * √(2π)` and restricting to `n ≥ 2`
(where `log n ≥ 0`, so the scale factor is nonnegative) gives
`‖h n - √(2π) * (n / log n)^(1/2)‖ ≤ c * ‖√(2π) * (n / log n)^(1/2)‖` eventually.
-/

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R2.H3 := by
  intro hUpper hLower
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hε : 0 < c * Real.sqrt (2 * Real.pi) := mul_pos hc hsqrt
  filter_upwards [hUpper (c * Real.sqrt (2 * Real.pi)) hε,
    hLower (c * Real.sqrt (2 * Real.pi)) hε,
    Filter.eventually_ge_atTop 2] with n hU hL hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hscale : 0 ≤ ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (by positivity) hlog) _
  have hnonneg : 0 ≤ Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
    mul_nonneg hsqrt.le hscale
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_le]
  constructor <;> linarith
