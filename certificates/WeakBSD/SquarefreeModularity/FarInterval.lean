import GeometricTail

/-! Exponential majorant beyond height 512 for the retained Mellin terms. -/
namespace Coefficients34
open Real Finset

private theorem finite_weight (m : ℕ) :
    ∑ k ∈ range m, (2*((k:ℝ)+1)*(1/2:ℝ)^k) = 8-4*((m:ℝ)+2)*(1/2:ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ,ih,pow_succ]; push_cast; ring

theorem far_axis_bound (q m : ℕ) (hq : Squarefree q) {lam y : ℝ}
    (hl : 1/22 ≤ lam) (hy : 512 ≤ y) :
    ∑ k ∈ range m, |(((BSDTwistPointTrace.curve (q:ℚ)).LFunction (k+1):ℤ):ℝ)| *
      exp (-(lam*((k:ℝ)+1)*y)) ≤ 8*exp (-y/22) := by
  have hyp : 0≤y := by linarith
  have hr : exp (-y/22) ≤ 1/2 := by
    rw [show -y/22 = -(y/22) by ring,exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (y/22)]
  calc
    _ ≤ ∑ k ∈ range m, (2*((k:ℝ)+1)*(1/2:ℝ)^k)*exp (-y/22) := by
      apply sum_le_sum
      intro k _
      have a := all_twist_bound q (k+1) hq
      have ha : |(((BSDTwistPointTrace.curve (q:ℚ)).LFunction (k+1):ℤ):ℝ)| ≤ 2*((k:ℝ)+1) := by
        exact_mod_cast a
      have hscale : -lam*y ≤ -y/22 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) hyp]
      have hterm : exp (-(lam*((k:ℝ)+1)*y)) ≤ exp (-y/22)*(1/2:ℝ)^k := by
        rw [show -(lam*((k:ℝ)+1)*y) = -lam*y + (k:ℝ)*(-lam*y) by ring,exp_add,exp_nat_mul]
        exact mul_le_mul (exp_le_exp.mpr hscale)
          (pow_le_pow_left₀ (exp_pos _).le ((exp_le_exp.mpr hscale).trans hr) k)
          (by positivity) (exp_pos _).le
      calc _ ≤ (2*((k:ℝ)+1))*(exp (-y/22)*(1/2:ℝ)^k) :=
              mul_le_mul ha hterm (exp_pos _).le (by positivity)
           _ = _ := by ring
    _ ≤ _ := by
      rw [←sum_mul,finite_weight]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith [show 0 ≤ 4*((m:ℝ)+2)*(1/2:ℝ)^m by positivity]

#print axioms far_axis_bound
end Coefficients34
