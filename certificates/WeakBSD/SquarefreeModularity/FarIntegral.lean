import LinearMoment

/-! Integrated bound above height 512 for every finite coefficient sum. -/
namespace Coefficients34
open Real Finset Set MeasureTheory

/-- At arbitrary finite cutoff, the contribution of the absolute coefficient
sum above height 512, in the coordinate t = y - 512. -/
theorem far_integral (q m : ℕ) (hq : Squarefree q) {lam : ℝ} (hl : 1/22 ≤ lam) :
    ∫ t in Ioi (0:ℝ), (∑ k ∈ range m,
      |(((BSDTwistPointTrace.curve (q:ℚ)).LFunction (k+1):ℤ):ℝ)| *
        exp (-(lam*((k:ℝ)+1)*(512+t))))*log (512+t)^2 < 0.000009 := by
  let C := 8*(9/16:ℝ)*exp (-(512/22:ℝ))
  have h1 : exp (-1:ℝ) ≤ 3/8 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [exp_one_gt_d9]
  have he : exp (-(512/22:ℝ)) ≤ (3/8:ℝ)^23 := calc
    _ ≤ exp ((23:ℕ)*(-1:ℝ)) := exp_le_exp.mpr (by norm_num)
    _ = exp (-1:ℝ)^23 := exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h1 _
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), C*((512+t)*exp (-(1/22:ℝ)*t)) := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun t => by positivity)
      · exact (linear_integrable 512 (by norm_num)).const_mul C
      · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        have ht' : 0<t := ht
        have haxis := far_axis_bound q m hq hl (y:=512+t) (by linarith)
        calc _ ≤ 8*exp (-(512+t)/22)*((9/16:ℝ)*(512+t)) :=
                mul_le_mul haxis (log_sq_le_linear (by linarith)) (sq_nonneg _) (by positivity)
             _ = _ := by dsimp [C]; rw [show -(512+t)/22 = -(512/22) + -(1/22)*t by ring,exp_add]; ring
    _ = C*(512/(1/22) + 1/(1/22)^2) := by rw [integral_const_mul,linear_integral 512 (by norm_num)]
    _ ≤ (8*(9/16:ℝ)*(3/8)^23)*(512/(1/22) + 1/(1/22)^2) := by dsimp [C]; gcongr
    _ < _ := by norm_num

#print axioms far_integral
end Coefficients34
