import research.KotzigThreshold

/-! # Rounded leaf counts and comparisons of reciprocal threshold powers -/
namespace KotzigThresholdFractions
open Filter Topology KotzigThreshold

theorem inverse_power (C : ℕ) (hC : 0 < C) (c : ℝ) :
    Tendsto (fun n => c/(scale n:ℝ)^C) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hC.ne').comp scale_real_tendsto)

/-- Constants can be absorbed whenever there is a strict exponent gap. -/
theorem separated (a b : ℕ) (gap : a < b) (c d : ℝ) (d0 : 0 < d) :
    ∀ᶠ n in atTop, c/(scale n:ℝ)^b < d/(scale n:ℝ)^a := by
  filter_upwards [(inverse_power (b-a) (by omega) c).eventually_lt_const d0] with n h
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have h' := (div_lt_iff₀ (pow_pos D0 (b-a))).mp h
  apply (div_lt_div_iff₀ (pow_pos D0 b) (pow_pos D0 a)).mpr
  rw [show b=a+(b-a) by omega,pow_add]
  have prod := mul_lt_mul_of_pos_left h' (pow_pos D0 a)
  nlinarith only [prod]

/-- Integer division by a fixed D-power still tends to infinity. -/
theorem quotient (C : ℕ) : Tendsto (fun n => n/(scale n)^C) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [(n_div_power C).eventually_ge_atTop (M:ℝ)] with n h
  apply (Nat.le_div_iff_mul_le (pow_pos (scale_pos n) C)).mpr
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have h' := (le_div_iff₀ (pow_pos D0 C)).mp h
  exact_mod_cast h'

/-- A positive rounded quotient loses at most a factor two in density. -/
theorem division_fraction (n d : ℕ) (n0 : 0 < n) (d0 : 0 < d) (q0 : 0 < n/d) :
    1/(2*(d:ℝ)) ≤ (n/d:ℕ)/(n:ℝ) ∧ (n/d:ℕ)/(n:ℝ) ≤ 1/(d:ℝ) := by
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have dr : (0:ℝ) < d := by exact_mod_cast d0
  have q1 : (1:ℝ) ≤ (n/d:ℕ) := by exact_mod_cast q0
  have up : (n/d:ℕ)*(d:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have natlo : n < (n/d+1)*d := by
    have h := Nat.div_add_mod n d
    have rem := Nat.mod_lt n d0
    nlinarith only [h,rem]
  have lo : (n:ℝ) < ((n/d:ℕ)+1)*(d:ℝ) := by exact_mod_cast natlo
  constructor
  · apply (div_le_div_iff₀ (by positivity : (0:ℝ) < 2*d) nr).mpr
    have h := mul_le_mul_of_nonneg_right q1 dr.le
    nlinarith only [lo,h]
  · apply (div_le_div_iff₀ nr dr).mpr
    simpa only [one_mul] using up

theorem fraction_bounds (C : ℕ) : ∀ᶠ n in atTop,
    1/(2*(scale n:ℝ)^C) ≤ ((n/(scale n)^C:ℕ):ℝ)/(n:ℝ) ∧
    ((n/(scale n)^C:ℕ):ℝ)/(n:ℝ) ≤ 1/(scale n:ℝ)^C := by
  filter_upwards [(quotient C).eventually_ge_atTop 1,eventually_ge_atTop 1] with n h hn
  simpa only [Nat.cast_pow] using division_fraction n ((scale n)^C) (by omega)
    (pow_pos (scale_pos n) C) (by omega)

theorem fraction_tendsto (C : ℕ) (hC : 0 < C) :
    Tendsto (fun n : ℕ => ((n/(scale n)^C:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ (inverse_power C hC 1)
  exact (fraction_bounds C).mono (fun _ h => h.2)

end KotzigThresholdFractions
