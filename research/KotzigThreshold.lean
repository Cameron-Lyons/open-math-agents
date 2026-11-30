import Mathlib

/-! # Growth of the exact catalogue threshold
The base-two logarithm and square root are natural-number operations,
including their rounding. -/
namespace KotzigThreshold
open Filter Topology

def root (n : ℕ) : ℕ := Nat.sqrt (Nat.log 2 n)
def scale (n : ℕ) : ℕ := 2^root n

theorem window (n : ℕ) (hn : 0 < n) :
    2^(root n)^2 ≤ n ∧ n < 2^(root n+1)^2 := by
  have low : (root n)^2 ≤ Nat.log 2 n := Nat.sqrt_le' _
  have high : Nat.log 2 n < (root n+1)^2 := Nat.lt_succ_sqrt' _
  exact ⟨(Nat.pow_le_pow_right (by decide) low).trans (Nat.pow_log_le_self 2 hn.ne'),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem root_tendsto : Tendsto root atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (2^(M^2))] with n h
  exact Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le (by decide : 1 < 2) h)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_tendsto : Tendsto scale atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [root_tendsto.eventually_ge_atTop M] with n h
  apply h.trans
  exact (Nat.lt_pow_self (by decide : 1 < 2)).le

theorem scale_real_tendsto : Tendsto (fun n => (scale n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp scale_tendsto

/-- Every fixed power of D is eventually below n. -/
theorem power_le (C : ℕ) : ∀ᶠ n in atTop, (scale n)^C ≤ n := by
  filter_upwards [root_tendsto.eventually_ge_atTop C,eventually_ge_atTop 1] with n h hn
  change (2^root n)^C ≤ n
  rw [← pow_mul]
  apply le_trans _ (window n (by omega)).1
  apply Nat.pow_le_pow_right (by decide)
  simpa [pow_two] using Nat.mul_le_mul_left (root n) h

/-- The catalogue scale is subpolynomial, with an extra D factor of room. -/
theorem power_div_n (C : ℕ) :
    Tendsto (fun n => (scale n : ℝ)^C/(n:ℝ)) atTop (𝓝 0) := by
  have inv : Tendsto (fun n => (1:ℝ)/(scale n:ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop scale_real_tendsto
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ inv
  filter_upwards [power_le (C+1),eventually_ge_atTop 1] with n bound hn
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have dpos : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  apply (div_le_div_iff₀ npos dpos).mpr
  have h : (scale n:ℝ)^(C+1) ≤ n := by exact_mod_cast bound
  simpa only [pow_succ,one_mul] using h

theorem n_div_power (C : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)/(scale n:ℝ)^C) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [scale_real_tendsto.eventually_ge_atTop M,power_le (C+1)] with n hm h
  apply hm.trans
  apply (le_div_iff₀ (by exact pow_pos (by exact_mod_cast scale_pos n) C)).mpr
  have h' : (scale n:ℝ)^(C+1) ≤ n := by exact_mod_cast h
  simpa only [pow_succ,mul_comm] using h'

end KotzigThreshold
