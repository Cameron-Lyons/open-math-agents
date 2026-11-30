import research.KotzigNibbleTime

/-! # Polynomial bounds for the logarithmic nibble schedule -/
namespace KotzigNibblePolynomialTime

theorem controlled (ε : ℝ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      (Real.exp (-δ))^m+32*m*δ^2 ≤ ε/2 ∧
      Real.exp (-2)*ε^2/16 ≤ (Real.exp (-2*δ))^m ∧
      (m:ℝ)*ε^3 ≤ 4096 ∧ ε^2/1024 ≤ δ := by
  obtain ⟨m,δ,δ0,_elapsed,loss,decay,rounds,step⟩ := KotzigNibbleTime.controlled ε ε0 ε1
  let t := Real.log (4/ε)
  have t0 : 0 < t := Real.log_pos ((one_lt_div ε0).mpr (by linarith))
  have logBound : t+1 ≤ 4/ε := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 4/ε by positivity)
    dsimp [t]
    linarith
  have tBound : (t+1)*ε ≤ 4 := (le_div_iff₀ ε0).mp logBound
  have tBound' : (t+2)*ε ≤ 5 := by nlinarith only [tBound,ε1]
  have square : ε^2 ≤ 1 := by nlinarith
  have factor : (128*(t+2)/ε+1)*ε^2 ≤ 641 := by
    have same : (128*(t+2)/ε+1)*ε^2 = 128*((t+2)*ε)+ε^2 := by field_simp
    rw [same]
    linarith
  have count : (m:ℝ)*ε^3 ≤ 4096 := calc
    _ ≤ ((t+1)*ε)*((128*(t+2)/ε+1)*ε^2) := by
      have h := mul_le_mul_of_nonneg_right rounds (show 0 ≤ ε^3 by positivity)
      change (m:ℝ)*ε^3 ≤ ((t+1)*(128*(t+2)/ε+1))*ε^3 at h
      nlinarith only [h]
    _ ≤ 4*641 := mul_le_mul tBound factor (by positivity) (by norm_num)
    _ ≤ 4096 := by norm_num
  have step' : ε^2/1024 ≤ ε/(128*(t+2)+ε) := by
    apply (le_div_iff₀ (show 0 < 128*(t+2)+ε by positivity)).mpr
    have h : (128*(t+2)+ε)*ε ≤ 641 := by nlinarith only [tBound',square]
    have h' := mul_le_mul_of_nonneg_right h ε0.le
    nlinarith only [h',ε0]
  have mpos : 0 < m := by
    by_contra h
    have mz : m=0 := by omega
    simp only [mz,pow_zero,Nat.cast_zero,mul_zero,zero_mul,add_zero] at loss
    linarith
  have mone : (1:ℝ) ≤ m := by exact_mod_cast mpos
  have δ1 : δ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right mone (sq_nonneg δ)
    have h' : 0 ≤ (Real.exp (-δ))^m := by positivity
    nlinarith only [h,h',loss,ε1,δ0,sq_nonneg (δ-1)]
  exact ⟨m,δ,δ0,δ1,loss,decay,count,step'.trans step⟩

end KotzigNibblePolynomialTime
