import FarInterval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Linear majorants and explicit bounds for the log-squared Mellin integrand. -/
namespace Coefficients34
open Real Set MeasureTheory

/-- Tangency of log at sqrt(y)/e gives a uniform linear bound for log². -/
theorem log_sq_le_linear {y : ℝ} (hy : 1 ≤ y) : log y ^ 2 ≤ (9/16:ℝ)*y := by
  have hy0 : 0 < y := by linarith
  have hs := Real.sqrt_pos.2 hy0
  have he : 0 < exp 1 := exp_pos _
  have h := log_le_sub_one_of_pos (div_pos hs he)
  rw [log_div hs.ne' he.ne', log_exp, log_sqrt hy0.le] at h
  have he' : (exp 1)⁻¹ ≤ 3/8 := by
    rw [inv_le_comm₀ he (by norm_num)]
    linarith [exp_one_gt_d9]
  have hb : log y ≤ (3/4:ℝ)*sqrt y := by
    simp only [div_eq_mul_inv] at h
    nlinarith [mul_le_mul_of_nonneg_left he' hs.le]
  have hpow := pow_le_pow_left₀ (log_nonneg hy) hb 2
  nlinarith [Real.sq_sqrt hy0.le]

theorem exponential_first_moment {c : ℝ} (hc : 0<c) :
    ∫ t in Ioi (0:ℝ), t * exp (-c*t) = 1/c^2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=1) (by norm_num) (by norm_num) hc
  norm_num [Real.rpow_neg hc.le] at h
  simpa [neg_mul,one_div] using h

theorem linear_integral (b : ℝ) {c : ℝ} (hc : 0<c) :
    ∫ t in Ioi (0:ℝ), (b+t)*exp (-c*t) = b/c + 1/c^2 := by
  have ht : IntegrableOn (fun t : ℝ => t*exp (-c*t)) (Ioi 0) := by
    by_contra hn
    exact (by positivity : 0 < 1/c^2).ne' ((exponential_first_moment hc).symm.trans (integral_undef hn))
  simp_rw [add_mul]
  rw [integral_add ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul b) ht,
    integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hc), exponential_first_moment hc]
  simp
  ring

theorem linear_integrable (b : ℝ) {c : ℝ} (hc : 0<c) (hb : 0≤b := by positivity) :
    IntegrableOn (fun t : ℝ => (b+t)*exp (-c*t)) (Ioi 0) := by
  by_contra hn
  exact (by positivity : 0 < b/c+1/c^2).ne' ((linear_integral b hc).symm.trans (integral_undef hn))

private theorem log_majorant {c t : ℝ} (ht : 0≤t) :
    exp (-c*(1+t)) * log (1+t)^2 ≤
      ((9/16:ℝ)*exp (-c))*((1+t)*exp (-c*t)) := by
  rw [show -c*(1+t) = -c + -c*t by ring,exp_add]
  calc _ ≤ (exp (-c)*exp (-c*t))*((9/16:ℝ)*(1+t)) :=
          mul_le_mul_of_nonneg_left (log_sq_le_linear (by linarith)) (by positivity)
       _ = _ := by ring

theorem integrable_moment {c : ℝ} (hc : 0<c) :
    IntegrableOn (fun t : ℝ => exp (-c*(1+t))*log (1+t)^2) (Ioi 0) := by
  apply ((linear_integrable 1 hc).const_mul ((9/16:ℝ)*exp (-c))).mono_nonneg
  · exact (by fun_prop : Measurable (fun t : ℝ => exp (-c*(1+t))*log (1+t)^2)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by positivity)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact log_majorant (le_of_lt ht)

theorem moment_le_inverse_sq {c : ℝ} (hc : 0<c) :
    moment c ≤ (9/16:ℝ)/c^2 := by
  have he : exp (-c) ≤ (1+c)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp c])
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), ((9/16:ℝ)*exp (-c))*((1+t)*exp (-c*t)) := by
      apply integral_mono_ae (integrable_moment hc) ((linear_integrable 1 hc).const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      exact log_majorant (le_of_lt ht)
    _ = (9/16:ℝ)*exp (-c)*(1/c+1/c^2) := by rw [integral_const_mul,linear_integral 1 hc]
    _ ≤ (9/16:ℝ)*(1+c)⁻¹*(1/c+1/c^2) := by gcongr
    _ = _ := by field_simp [show 1+c ≠ 0 by linarith]; ring

#print axioms moment_le_inverse_sq
end Coefficients34
