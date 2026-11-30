import research.KotzigCaseAFinishGeometry

/-! # The polynomial amplification error with rounded sample sizes -/
namespace KotzigCaseAFinishAmplification
open Filter Topology KotzigThreshold KotzigCaseAFinishGeometry

noncomputable def error (n : ℕ) : ℝ :=
  (64*(2*(n:ℝ)+1)^3)^2/
    ((⌊beta n*n⌋₊:ℝ)*(p n/2)^2*(⌈(palette n/2)*n⌉₊:ℝ))^4

theorem bound : ∀ᶠ n : ℕ in atTop,
    error n ≤ ((64*3^3)^2*(4*19200^2)^4:ℝ)*(scale n:ℝ)^28028/(n:ℝ)^2 := by
  filter_upwards [capacity,lower_bounds,gates,eventually_ge_atTop 1] with n cap lower gates hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  let b : ℝ := ⌊beta n*n⌋₊
  let a : ℝ := ⌈(palette n/2)*n⌉₊
  have bn : beta n*n/2 ≤ b := by
    have h := Nat.lt_floor_add_one (beta n*n)
    change beta n*n < b+1 at h
    linarith only [h,gates.2.2.2.2.2.1]
  have blo : (n:ℝ)/(2*(scale n:ℝ)^7000) ≤ b := by
    have h := mul_le_mul_of_nonneg_right lower.2.1 n0.le
    have eq : (n:ℝ)/(2*(scale n:ℝ)^7000)=((1/(scale n:ℝ)^7000)*n)/2 := by ring
    rw [eq]
    linarith only [h,bn]
  have alo : (n:ℝ)/(2*(scale n:ℝ)^7) ≤ a := by
    have h := mul_le_mul_of_nonneg_right cap.2.2.2.2.2.1 n0.le
    have ac := Nat.le_ceil ((palette n/2)*n)
    change (palette n/2)*n ≤ a at ac
    have eq : (n:ℝ)/(2*(scale n:ℝ)^7)=((1/(scale n:ℝ)^7)*n)/2 := by ring
    rw [eq]
    linarith only [h,ac]
  have plo : (1/19200:ℝ) ≤ p n/2 := by linarith only [cap.2.2.2.2.2.2.1]
  have p2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/19200) plo 2
  have b0 : 0 ≤ b := (by positivity : (0:ℝ) ≤ (n:ℝ)/(2*(scale n:ℝ)^7000)).trans blo
  have first := mul_le_mul blo p2 (by norm_num : (0:ℝ) ≤ (1/19200:ℝ)^2) b0
  have both := mul_le_mul first alo (by positivity : (0:ℝ) ≤ (n:ℝ)/(2*(scale n:ℝ)^7))
    (mul_nonneg b0 (sq_nonneg (p n/2)))
  let base : ℝ := (n:ℝ)^2/(4*19200^2*(scale n:ℝ)^7007)
  have base0 : 0 < base := by dsimp [base]; positivity
  have baseEq : ((n:ℝ)/(2*(scale n:ℝ)^7000))*(1/19200:ℝ)^2*((n:ℝ)/(2*(scale n:ℝ)^7))=base := by
    dsimp [base]
    field_simp
    <;> ring
  rw [baseEq] at both
  have denominator := pow_le_pow_left₀ base0.le both 4
  have host : 2*(n:ℝ)+1 ≤ 3*n := by linarith only [n1]
  have host3 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*n+1) host 3
  have numerator := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 64*(2*n+1)^3)
    (mul_le_mul_of_nonneg_left host3 (by norm_num : (0:ℝ) ≤ 64)) 2
  change (64*(2*(n:ℝ)+1)^3)^2/(b*(p n/2)^2*a)^4 ≤ _
  calc
    _ ≤ (64*(2*(n:ℝ)+1)^3)^2/base^4 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos base0 4) denominator
    _ ≤ (64*(3*(n:ℝ))^3)^2/base^4 := div_le_div_of_nonneg_right numerator (pow_pos base0 4).le
    _ = _ := by
      dsimp [base]
      field_simp
      <;> ring

theorem tendsto_error : Tendsto error atTop (𝓝 0) := by
  have invn : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have limit := ((power_div_n 28028).mul invn).const_mul ((64*3^3)^2*(4*19200^2)^4:ℝ)
  simp only [mul_zero] at limit
  apply squeeze_zero' (Eventually.of_forall (fun n => by unfold error; positivity)) _ limit
  filter_upwards [bound] with n h
  exact h.trans_eq (by ring)

end KotzigCaseAFinishAmplification
