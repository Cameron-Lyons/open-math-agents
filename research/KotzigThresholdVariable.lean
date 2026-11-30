import research.KotzigThresholdDecay

/-! # Growth and concentration with a varying coefficient -/
namespace KotzigThresholdVariable
open Filter Topology KotzigThreshold

theorem grow (C : ℕ) (c : ℝ) (c0 : 0 < c) (f : ℕ → ℝ)
    (lower : ∀ᶠ n in atTop, c/(scale n:ℝ)^C ≤ f n) :
    Tendsto (fun n : ℕ => f n*n) atTop atTop := by
  have h : Tendsto (fun n : ℕ => c*((n:ℝ)/(scale n:ℝ)^C)) atTop atTop :=
    (n_div_power C).const_mul_atTop c0
  apply tendsto_atTop_mono' atTop _ h
  filter_upwards [lower] with n hn
  have bound := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) n)
  exact (by ring : c*((n:ℝ)/(scale n:ℝ)^C)=(c/(scale n:ℝ)^C)*n).trans_le bound

theorem concentration (C k : ℕ) (c : ℝ) (c0 : 0 < c) (f : ℕ → ℝ)
    (lower : ∀ᶠ n in atTop, c/(scale n:ℝ)^C ≤ f n) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*Real.exp (-f n*n)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
    (KotzigThresholdDecay.concentration C k c c0)
  filter_upwards [lower] with n hn
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg n) k)
  apply Real.exp_le_exp.mpr
  have bound := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) n)
  calc
    -f n*n = -(f n*n) := by ring
    _ ≤ -((c/(scale n:ℝ)^C)*n) := neg_le_neg bound
    _ = -c*n/(scale n:ℝ)^C := by ring

end KotzigThresholdVariable
