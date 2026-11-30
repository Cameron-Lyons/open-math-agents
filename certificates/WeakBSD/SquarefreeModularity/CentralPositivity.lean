import LinearMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strict positivity of the upper second Mellin moment for every coefficient-
matching cusp form of the congruent-number curve E₃₄. The first term dominates
all negative terms by a finite rational certificate and an absolute tail bound. -/

namespace Coefficients34
open Real MeasureTheory Set

theorem leading_moment_lower {c : ℝ} (hc : 0<c) (h21 : c ≤ 1/21) :
    54 < moment c := by
  have hbase : (8/3:ℝ) ≤ log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    linarith [Real.log_two_gt_d9]
  have hExp : 4/11 ≤ exp (-c*16) := calc
    _ ≤ (exp 1)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (exp_pos _)]
      linarith [exp_one_lt_d9]
    _ = exp (-1:ℝ) := (exp_neg _).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hinv : (21:ℝ) ≤ c⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hc]
    simpa [one_div] using h21
  calc
    (54:ℝ) < (64/9:ℝ)*(4/11)*21 := by norm_num
    _ ≤ (64/9:ℝ)*exp (-c*16)*c⁻¹ := by gcongr
    _ = ∫ t in Ioi (15:ℝ), ((64/9:ℝ)*exp (-c))*exp (-c*t) := by
      rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hc),
        show -c*16 = -c + -c*15 by ring,exp_add]
      ring
    _ ≤ ∫ t in Ioi (15:ℝ), exp (-c*(1+t))*log (1+t)^2 := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun t => by positivity)
      · exact (integrable_moment hc).mono_set (Ioi_subset_Ioi (by norm_num))
      · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        have ht' : 15<t := ht
        have hlog : (8/3:ℝ) ≤ log (1+t) :=
          hbase.trans (log_le_log (by norm_num) (by linarith))
        have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) hlog 2
        rw [show -c*(1+t) = -c + -c*t by ring,exp_add]
        calc _ = (exp (-c)*exp (-c*t))*(64/9) := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ moment c := setIntegral_mono_set (integrable_moment hc)
        (Filter.Eventually.of_forall (fun t => by positivity))
        (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤15)).eventuallyLE

#print axioms leading_moment_lower
end Coefficients34

namespace Coefficients34
open Real Finset

noncomputable def term (n : ℕ) : ℝ :=
  (((BSDTwistPointTrace.curve (34:ℚ)).LFunction n : ℤ):ℝ) *
    moment ((2*π/136)*(n:ℝ))

attribute [irreducible] term

private def loss (n : ℕ) : ℚ :=
  ((max (-(table.getD n 0)) 0 : ℤ) : ℚ) * (9/16:ℚ) * 22^2 / (n:ℚ)^2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem total_loss : ∑ k ∈ range 127, loss (k+2) < 51 := by decide +kernel

private theorem single_loss (n : ℕ) (hn : 0<n) (hm : n≤128) :
    -((loss n:ℚ):ℝ) ≤ term n := by
  let a := table.getD n 0
  let c := (2*π/136)*(n:ℝ)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hscale : (n:ℝ)/22 ≤ c := by
    dsimp [c]
    nlinarith [mul_nonneg (show 0≤2*π/136-1/22 by linarith [pi_gt_d2]) hn'.le]
  have hc : 0<c := lt_of_lt_of_le (by positivity) hscale
  have hpos : 0 ≤ moment c := MeasureTheory.integral_nonneg (fun t => by positivity)
  have hbound : moment c ≤ (9/16:ℝ)*22^2/(n:ℝ)^2 := calc
    _ ≤ (9/16:ℝ)/c^2 := moment_le_inverse_sq hc
    _ ≤ (9/16:ℝ)/((n:ℝ)/22)^2 := by gcongr
    _ = _ := by ring
  have hm0 : (0:ℝ) ≤ (max (-a) 0:ℤ) := by exact_mod_cast le_max_right (-a) 0
  have hma : -(a:ℝ) ≤ (max (-a) 0:ℤ) := by exact_mod_cast le_max_left (-a) 0
  have h := mul_le_mul hma hbound hpos hm0
  have hloss : ((loss n:ℚ):ℝ) =
      ((max (-a) 0:ℤ):ℝ) * ((9/16:ℝ)*22^2/(n:ℝ)^2) := by
    dsimp only [loss,a]
    push_cast
    ring
  unfold term
  rw [all_coefficients n hm]
  change -((loss n:ℚ):ℝ) ≤ (a:ℝ)*moment c
  rw [hloss]
  simpa only [neg_mul,neg_neg] using neg_le_neg h

theorem finite_moment_lower : 3 < ∑ k ∈ range 128, term (k+1) := by
  have hfirst : 54 < term 1 := by
    have ha : (BSDTwistPointTrace.curve (34:ℚ)).LFunction 1 = 1 :=
      (all_coefficients 1 (by norm_num)).trans (by decide +kernel)
    simpa only [term,ha,Int.cast_one,Nat.cast_one,one_mul,mul_one] using
      leading_moment_lower (c:=2*π/136) (by positivity) (by linarith [pi_lt_d2])
  have hneg := sum_le_sum (s:=range 127) (f:=fun k => -((loss (k+2):ℚ):ℝ))
    (g:=fun k => term (k+2)) (fun k hk => single_loss (k+2) (by omega) (by simp at hk; omega))
  have hnum : (∑ k ∈ range 127, ((loss (k+2):ℚ):ℝ)) < 51 := by exact_mod_cast total_loss
  rw [sum_neg_distrib] at hneg
  rw [show 128 = 127+1 by rfl,sum_range_succ']
  linarith

#print axioms finite_moment_lower
end Coefficients34

namespace Coefficients34
open Real Set MeasureTheory Finset

private theorem shift_term (k : ℕ) : term (k+128+1) =
    (((BSDTwistPointTrace.curve (34:ℚ)).LFunction (k+129) : ℤ):ℝ) *
      moment ((2*π/136)*((k:ℝ)+129)) := by
  rw [term]
  congr 2
  push_cast
  ring

theorem absolute_series : Summable (fun k : ℕ => |term (k+1)|) := by
  apply (summable_nat_add_iff 128).mp
  change Summable (fun k : ℕ => |term (k+128+1)|)
  simp_rw [shift_term]
  exact (absolute_tail_summable_and_lt 34 (by decide +kernel) (by linarith [pi_gt_d2])).1

set_option maxHeartbeats 800000 in
theorem full_series_lower : (1:ℝ) < ∑' k : ℕ, term (k+1) := by
  have hs : Summable (fun k : ℕ => term (k+1)) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using absolute_series
  have habs : Summable (fun k : ℕ => |term (k+128+1)|) :=
    (summable_nat_add_iff (f:=fun i : ℕ => |term (i+1)|) 128).mpr absolute_series
  have htail : ∑' k : ℕ, |term (k+128+1)| < 1.84 := by
    simp_rw [shift_term]
    exact curve34_absolute_tail
  have hnorm := norm_tsum_le_tsum_norm (f:=fun k : ℕ => term (k+128+1)) habs
  rw [Real.norm_eq_abs] at hnorm
  have hlower := neg_abs_le (∑' k : ℕ, term (k+128+1))
  have hfinite := finite_moment_lower
  rw [← hs.sum_add_tsum_nat_add 128]
  change (1:ℝ) < (∑ k ∈ range 128, term (k+1)) + ∑' k : ℕ, term (k+128+1)
  change |∑' k : ℕ, term (k+128+1)| ≤ ∑' k : ℕ, |term (k+128+1)| at hnorm
  linarith

noncomputable def axisTerm (k : ℕ) (t : ℝ) : ℝ :=
  (((BSDTwistPointTrace.curve (34:ℚ)).LFunction (k+1):ℤ):ℝ) *
      (exp (-((2*π/136)*((k+1:ℕ):ℝ))*(1+t))*log (1+t)^2)

private theorem integral_constant_abs {μ : Measure ℝ} (a : ℝ) (g : ℝ → ℝ)
    (hg : ∀ t, 0 ≤ g t) :
    (∫ t, ‖a*g t‖ ∂μ) = |a*(∫ t, g t ∂μ)| := by
  have hgi : 0 ≤ ∫ t, g t ∂μ := integral_nonneg (fun t => hg t)
  simp only [Real.norm_eq_abs,abs_mul,show ∀ t, |g t|=g t from fun t => abs_of_nonneg (hg t),
    integral_const_mul,abs_of_nonneg hgi]

theorem axis_integral_lower :
    (1:ℝ) < ∫ t in Ioi (0:ℝ), ∑' k : ℕ, axisTerm k t := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hi (k : ℕ) : Integrable (axisTerm k) μ :=
    (integrable_moment (c:=(2*π/136)*((k+1:ℕ):ℝ)) (by positivity)).const_mul _
  have hv (k : ℕ) : ∫ t, axisTerm k t ∂μ = term (k+1) := by
    unfold axisTerm term moment
    exact integral_const_mul _ _
  have hn (k : ℕ) : ∫ t, ‖axisTerm k t‖ ∂μ = |term (k+1)| := by
    unfold axisTerm term moment
    apply integral_constant_abs
    intro t
    positivity
  have hsum : Summable (fun k : ℕ => ∫ t, ‖axisTerm k t‖ ∂μ) := by
    simpa only [hn] using absolute_series
  have h := integral_tsum_of_summable_integral_norm hi hsum
  simp_rw [hv] at h
  exact h ▸ full_series_lower

#print axioms full_series_lower
#print axioms axis_integral_lower
end Coefficients34

namespace Coefficients34
open UpperHalfPlane hiding I
open MatrixGroups CongruenceSubgroup MeasureTheory Set

theorem matching_axis_integral {N : ℕ} [NeZero N] (F : CuspForm (Gamma0 N) 2)
    (hF : ∀ n : ℕ, 1≤n → (qExpansion 1 F).coeff n =
       ((BSDTwistPointTrace.curve (34:ℚ)).LFunction n : ℂ)) :
    (1:ℝ) < ∫ t in Ioi (0:ℝ),
      (F (ofComplex (Complex.I*((1+t)/136:ℝ)))).re * Real.log (1+t)^2 := by
  have hp : (1:ℝ) ∈ ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods :=
    (strictWidthInfty_Gamma0 N) ▸ Subgroup.strictWidthInfty_mem_strictPeriods _
  apply lt_of_lt_of_eq axis_integral_lower
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : (0:ℝ)<t := ht
  let u : ℝ := (1+t)/136
  let z := ofComplex (Complex.I*(u:ℂ))
  let r := Real.exp (-2*Real.pi*u)
  have hu : 0<u := by dsimp [u]; positivity
  have hz : (z:ℂ) = Complex.I*u := congrArg (fun w : ℍ => (w:ℂ))
    (ofComplex_apply_of_im_pos (z:=Complex.I*(u:ℂ)) (by simpa using hu))
  have hq : Function.Periodic.qParam 1 z = (r:ℂ) := by
    rw [Function.Periodic.qParam,hz,Complex.ofReal_one,div_one]
    dsimp [r]
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination 2*(Real.pi:ℂ)*u*Complex.I_sq
  let f (n : ℕ) := (qExpansion 1 F).coeff n * Function.Periodic.qParam 1 z ^ n
  have hs : HasSum f (F z) := ModularForm.hasSum_qExpansion F one_pos hp z
  have hz0 : f 0 = 0 := by simp [f,CuspFormClass.qExpansion_coeff_zero F one_pos hp]
  have hshift : HasSum (fun k : ℕ => f (k+1)) (F z) := by
    apply (hasSum_nat_add_iff 1).mpr
    simpa [hz0] using hs
  have hreal := (Complex.hasSum_re hshift).mul_right (Real.log (1+t)^2)
  apply HasSum.tsum_eq
  refine hreal.congr_fun (fun k => ?_)
  dsimp only [f]
  rw [hF _ (by omega),hq, ← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  unfold axisTerm
  dsimp [r]
  rw [← Real.exp_nat_mul]
  have heq : ((k+1:ℕ):ℝ)*(-2*Real.pi*u) =
      -((2*Real.pi/136)*((k+1:ℕ):ℝ))*(1+t) := by dsimp [u]; ring
  rw [heq]
  ring

#print axioms matching_axis_integral
end Coefficients34
