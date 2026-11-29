import CoefficientTail
import Mathlib.MeasureTheory.Integral.Gamma

/-! Continuous upper bound for the individual terms of the second Mellin
moment after the change of variables y=1+t. -/
namespace Coefficients34
open Real Set MeasureTheory

theorem exponential_second_moment {c : ℝ} (hc : 0<c) :
    ∫ t in Ioi (0:ℝ), t^2 * exp (-c*t) = 2/c^3 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=2) (by norm_num) (by norm_num) hc
  have hg : Gamma 3 = 2 := by convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num
  norm_num [hg,Real.rpow_neg hc.le] at h
  calc
    _ = ∫ t in Ioi (0:ℝ), t^2 * exp (-(c*t)) := by simp only [neg_mul]
    _ = (c^3)⁻¹*2 := h
    _ = _ := by ring

theorem log_second_moment_le {c : ℝ} (hc : 0<c) :
    ∫ t in Ioi (0:ℝ), exp (-c*(1+t)) * (log (1+t))^2 ≤ exp (-c)*(2/c^3) := by
  have hi : IntegrableOn (fun t : ℝ => t^2 * exp (-c*t)) (Ioi 0) := by
    by_contra h
    have hz := integral_undef h
    rw [exponential_second_moment hc] at hz
    exact (by positivity : 0 < 2/c^3).ne' hz
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), exp (-c) * (t^2 * exp (-c*t)) := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun t => by positivity)
      · exact hi.const_mul _
      · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        have ht' : 0<t := ht
        have hlo : 0 ≤ log (1+t) := log_nonneg (by linarith)
        have hhi : log (1+t) ≤ t := by simpa using log_le_sub_one_of_pos (by linarith : 0<1+t)
        have hs : (log (1+t))^2 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (add_nonneg hlo ht'.le)]
        rw [show -c*(1+t) = -c + -c*t by ring,exp_add]
        calc _ ≤ (exp (-c)*exp (-c*t))*t^2 := mul_le_mul_of_nonneg_left hs (by positivity)
             _ = _ := by ring
    _ = _ := by rw [integral_const_mul,exponential_second_moment hc]

#print axioms log_second_moment_le
end Coefficients34
