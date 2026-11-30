import research.KotzigThresholdDecay

/-! # The reservoir error envelopes used by the finite construction -/
namespace KotzigThresholdTails
open Filter Topology KotzigThreshold KotzigThresholdDecay

theorem concentration (C k L : ℕ) (c : ℝ) (c0 : 0 < c) :
    Tendsto (fun n : ℕ => (scale n:ℝ)^L*(n:ℝ)^k*Real.exp (-c*n/(scale n:ℝ)^C)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
    (KotzigThresholdDecay.concentration C (k+1) c c0)
  filter_upwards [power_le L] with n h
  have h' : (scale n:ℝ)^L ≤ n := by exact_mod_cast h
  have bound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h' (pow_nonneg (Nat.cast_nonneg n) k))
    (Real.exp_pos (-c*n/(scale n:ℝ)^C)).le
  simpa only [pow_succ,mul_comm (n:ℝ) ((n:ℝ)^k)] using bound

theorem linear_concentration (C L : ℕ) (c : ℝ) (c0 : 0 < c) :
    Tendsto (fun n : ℕ => (scale n:ℝ)^L*(2*(n:ℝ)+1)*Real.exp (-c*n/(scale n:ℝ)^C)) atTop (𝓝 0) := by
  have h := ((concentration C 1 L c c0).const_mul 2).add (concentration C 0 L c c0)
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro n
  simp only [pow_one,pow_zero]
  ring

theorem stars (C k : ℕ) (hC : 0 < C) (c : ℝ) (c0 : 0 < c) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*Real.exp (-c*(scale n:ℝ)^C)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
    (KotzigThresholdDecay.stars k c c0)
  apply Eventually.of_forall
  intro n
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg n) k)
  apply Real.exp_le_exp.mpr
  have D1 : (1:ℝ) ≤ scale n := by exact_mod_cast scale_pos n
  have h : (scale n:ℝ) ≤ (scale n:ℝ)^C := by
    simpa only [pow_one] using pow_le_pow_right₀ D1 (show 1 ≤ C by omega)
  have hc := mul_le_mul_of_nonneg_left h c0.le
  linarith only [hc]

/-- The explicit regularity tail, including its positive offset, tends
to zero after any fixed D-power number of layers. -/
theorem regularity (C L : ℕ) (a : ℝ) (a0 : 0 < a) :
    Tendsto (fun n : ℕ => (scale n:ℝ)^L*(2*(n:ℝ)+1)*
      Real.exp ((a/(scale n:ℝ)^C)/96-(a/(scale n:ℝ)^C)^2*(2*n+1)/576)) atTop (𝓝 0) := by
  have limit := (linear_concentration (C*2) L (a^2/576) (by positivity)).const_mul (Real.exp (a/96))
  simp only [mul_zero] at limit
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ limit
  apply Eventually.of_forall
  intro n
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have D1 : (1:ℝ) ≤ scale n := by exact_mod_cast scale_pos n
  let κ := a/(scale n:ℝ)^C
  have small : κ ≤ a := by
    apply (div_le_iff₀ (pow_pos D0 C)).mpr
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := C) D1) a0.le
    simpa only [mul_one] using h
  have eq : κ^2*n/576=(a^2/576)*n/(scale n:ℝ)^(C*2) := by
    dsimp [κ]
    simp only [div_pow,← pow_mul]
    ring
  have host := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 2*n+1 by linarith [Nat.cast_nonneg (α:=ℝ) n]) (sq_nonneg κ)
  have tail : Real.exp (κ/96-κ^2*(2*n+1)/576) ≤ Real.exp (a/96)*Real.exp (-(a^2/576)*n/(scale n:ℝ)^(C*2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have neg : -(a^2/576)*n/(scale n:ℝ)^(C*2) = -κ^2*n/576 := by
      calc
        _ = -((a^2/576)*n/(scale n:ℝ)^(C*2)) := by ring
        _ = -(κ^2*n/576) := congrArg Neg.neg eq.symm
        _ = _ := by ring
    rw [neg]
    linarith only [small,host]
  have bound := mul_le_mul_of_nonneg_left tail (show 0 ≤ (scale n:ℝ)^L*(2*n+1) by positivity)
  exact bound.trans_eq (by ring)

end KotzigThresholdTails
