import research.KotzigLargeStarExtension

/-! # A logarithmic degree threshold for the large-star extension -/
namespace KotzigLargeStarRate
open Filter

/-- Each forest on the cyclic host has at most 2n+1 centres. For that many
centres, the explicit error in 6.3 tends to zero at a logarithmic minimum
degree, uniformly over all the other input data. -/
theorem logarithmic (t β ε : ℝ) (t0 : 0 < t) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j d : ℕ, j ≤ 2*n+1 →
      2*Real.log (2*n+1) ≤ (β/16)^2*d →
      2*Real.exp (-t^2*n) + j*Real.exp (-(β/16)^2*d) < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (4/(t^2*ε)) (2/ε))
  filter_upwards [eventually_ge_atTop N] with n ge
  intro j d size threshold
  have hmax := hN.trans_le (Nat.cast_le.mpr ge)
  have p : (0:ℝ) < 2*n+1 := by positivity
  have small := (div_lt_iff₀ (by positivity : 0 < t^2*ε)).mp ((le_max_left ..).trans_lt hmax)
  have big := (div_lt_iff₀ ε0).mp ((le_max_right ..).trans_lt hmax)
  have den : (0:ℝ) < 1+t^2*n := by positivity
  have left : 2*Real.exp (-t^2*n) < ε/2 := by
    rw [neg_mul,Real.exp_neg]
    have bound := Real.add_one_le_exp (t^2*n)
    rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left bound ε0.le]
  have expbound : Real.exp (-(β/16)^2*d) ≤ ((2*n+1:ℝ)^2)⁻¹ := by
    rw [← Real.exp_log p,← Real.exp_nat_mul,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    norm_num; linarith
  have first := mul_le_mul_of_nonneg_left expbound (Nat.cast_nonneg j)
  have js : (j:ℝ) ≤ 2*n+1 := by exact_mod_cast size
  have right : (j:ℝ)*Real.exp (-(β/16)^2*d) < ε/2 := by
    apply lt_of_le_of_lt (first.trans (mul_le_mul_of_nonneg_right js (by positivity))) _
    rw [mul_inv_lt_iff₀ (sq_pos_of_pos p)]
    have b : 2 < ε*(2*n+1) := by nlinarith [mul_nonneg ε0.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    nlinarith [mul_lt_mul_of_pos_right b p]
  linarith

end KotzigLargeStarRate

