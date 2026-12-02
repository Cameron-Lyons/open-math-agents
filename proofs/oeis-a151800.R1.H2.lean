import OMAReductions.R_oeis_a151800_R1

-- Credit: @Cameron-Lyons

open Real

/-- The tangent line to the exponential at one controls the two powers of log
that occur in the derivative estimate. -/
private theorem log_bounds {x : ℝ} (hx : 1 ≤ x) :
    (log x)^2 ≤ x ∧ (log x)^3 ≤ 2*x := by
  have hx0 : 0 < x := by linarith
  have hL := log_nonneg hx
  have tangent (t : ℝ) : exp 1 * t ≤ exp t := calc
    exp 1 * t ≤ exp 1 * exp (t-1) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (t-1)]) (exp_pos 1).le
    _ = exp t := by rw [← exp_add]; congr 1; ring
  have h2 : log x ≤ exp (log x/2) := by
    nlinarith [tangent (log x/2), mul_nonneg (sub_nonneg.mpr exp_one_gt_two.le) hL]
  have h3 : 5*log x ≤ 6*exp (log x/3) := by
    nlinarith [tangent (log x/3), mul_nonneg (show 0 ≤ exp 1 - 5/2 by linarith [exp_one_gt_d9]) hL]
  have e2 : exp (log x/2)^2 = x := by
    rw [← exp_nat_mul]; norm_num; rw [show 2*(log x/2) = log x by ring, exp_log hx0]
  have e3 : exp (log x/3)^3 = x := by
    rw [← exp_nat_mul]; norm_num; rw [show 3*(log x/3) = log x by ring, exp_log hx0]
  constructor
  · exact (pow_le_pow_left₀ hL h2 2).trans e2.le
  · have hc := pow_le_pow_left₀ (show 0 ≤ 5*log x by positivity) h3 3
    nlinarith only [hc, e3, hx0]

private theorem deriv_estimate {x : ℝ} (hx : 1 ≤ x) :
    ∃ d : ℝ, 0 ≤ d ∧
      HasDerivAt (fun z : ℝ => exp (log z * exp (log z / z)) - z) d x := by
  have hx0 : 0 < x := by linarith
  let L := log x
  let u := L/x
  let a := L^2/x
  let v := exp u
  let w := L*(v-1)
  have hL : 0 ≤ L := log_nonneg hx
  have hu : 0 ≤ u := div_nonneg hL hx0.le
  obtain ⟨hsq,hcube⟩ := log_bounds hx
  have ha : a ≤ 1 := (div_le_one hx0).2 hsq
  have hprod : a^2 ≤ 2*u := by
    dsimp only [a,u]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hcube hL]
  have hwa : a ≤ w := by
    have h := mul_le_mul_of_nonneg_left (show u ≤ v-1 by linarith [add_one_le_exp u]) hL
    calc
      a = L*u := by dsimp [a,u]; ring
      _ ≤ w := h
  have fac : 0 ≤ 1+u-a := by linarith
  have he : 1+a+u ≤ exp (w+u) := by linarith [add_one_le_exp (w+u)]
  refine ⟨exp (w+u)*(1+u-a)-1, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right he fac, sq_nonneg u]
  · have ider := hasDerivAt_id x
    have ld := Real.hasDerivAt_log hx0.ne'
    have der := ((ld.mul ((ld.div ider hx0.ne').exp)).exp).sub ider
    have eh : exp (L*v) = exp w * x := by
      rw [show L*v = w+L by dsimp [w]; ring, exp_add, exp_log hx0]
    have eq : exp (w+u)*(1+u-a)-1 =
        exp (L*v)*(x⁻¹*v+L*(v*((x⁻¹*x-L*1)/x^2)))-1 := by
      rw [eh, exp_add]
      dsimp only [v,a,u]
      field_simp
      ring
    rw [eq]
    exact der

theorem OMA.solution : OMA.R_oeis_a151800_R1.H2 := by
  constructor
  · let f := fun z : ℝ => exp (log z * exp (log z / z)) - z
    have hd {z : ℝ} (hz : z ∈ Set.Ici (4:ℝ)) : ∃ d, 0 ≤ d ∧ HasDerivAt f d z :=
      deriv_estimate (by have : (4:ℝ) ≤ z := hz; linarith)
    have mono : MonotoneOn f (Set.Ici 4) := monotoneOn_of_deriv_nonneg (convex_Ici 4)
      (fun z hz => (hd hz).choose_spec.2.continuousAt.continuousWithinAt)
      (fun z hz => (hd (interior_subset hz)).choose_spec.2.differentiableAt.differentiableWithinAt)
      (fun z hz => by obtain ⟨d, h, hd'⟩ := hd (interior_subset hz); rwa [hd'.deriv])
    intro x hx y hy hxy
    have hx' : 0 < x := by have : (4:ℝ) ≤ x := hx; linarith
    have hy' : 0 < y := by have : (4:ℝ) ≤ y := hy; linarith
    simpa only [f, rpow_def_of_pos hx', rpow_def_of_pos hy', mul_one_div] using mono hx hy hxy
  · have high : (4/3:ℝ) < 4 ^ ((1:ℝ)/4) := by
      rw [one_div, Real.lt_rpow_inv_iff_of_pos] <;> norm_num
    have low : (5:ℝ) < 4 ^ (4/3:ℝ) := by
      rw [show (4/3:ℝ) = 4*(3:ℝ)⁻¹ by ring, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),
        Real.lt_rpow_inv_iff_of_pos] <;> norm_num
    exact low.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) high)
