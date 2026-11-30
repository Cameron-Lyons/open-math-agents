import ShellAsymptotic
import CubeLower

/-! For every integer s≥6, the reduced-denominator linear forms of the Euler
approximants to η(s) tend to positive infinity. Thus they cannot witness the
irrationality of any of the individual odd zeta values in the assignment. -/
namespace OddZetaEuler
open Real Filter
open scoped Topology

theorem denominator_exp {s : ℕ} (hs : 6≤s) : ∀ᶠ N : ℕ in atTop,
    2^(3*(N/2)) ≤ (eulerQ s N).den := by
  have half := (Nat.tendsto_div_const_atTop (n:=2) (by decide)).eventually shell_log_lower
  filter_upwards [half,eventually_ge_atTop 4] with N hn hN
  let n := N/2
  have sp : 0 < (shellProduct n:ℝ) := by exact_mod_cast shell_positive n
  have power : 2^n ≤ shellProduct n ^2 := by
    have r : (2:ℝ)^n ≤ (shellProduct n:ℝ)^2 := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      change (n:ℝ)*(Real.log 2 / 2) ≤ Real.log (shellProduct n) at hn
      push_cast
      linarith
    exact_mod_cast r
  calc
    2^(3*(N/2)) = (2^n)^3 := by rw [←pow_mul]; congr 1; exact Nat.mul_comm _ _
    _ ≤ (shellProduct n ^2)^3 := Nat.pow_le_pow_left power 3
    _ = shellProduct n ^6 := by rw [←pow_mul]
    _ ≤ shellProduct n ^s := Nat.pow_le_pow_right (shell_positive n) hs
    _ ≤ _ := Nat.le_of_dvd (eulerQ s N).den_pos (shell_dvd_reduced_denominator s N (by omega) hN)

private theorem poly_le_pow (n : ℕ) (hn : 16≤n) : 4*(2*n+2)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    have sq : 2*2 ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

theorem eventually_reduced_error {s : ℕ} (hs : 6≤s) : ∀ᶠ N : ℕ in atTop,
    (N:ℝ) ≤ ((eulerQ s N).den:ℝ) * (targetIntegral s - (eulerQ s N:ℝ)) := by
  filter_upwards [denominator_exp hs,eventually_ge_atTop 32] with N big hN
  let n := N/2
  have hn : 16≤n := by dsimp [n]; omega
  have bound : N≤2*n+1 := by dsimp [n]; omega
  have cost : 2^N * (2*(N+1)*N) ≤ (eulerQ s N).den := by
    apply le_trans _ big
    calc
      2^N * (2*(N+1)*N) ≤ 2^(2*n+1) * (2*(2*n+2)*(2*n+2)) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bound)
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
      _ = 2^(2*n) * (4*(2*n+2)^2) := by rw [pow_succ]; ring
      _ ≤ 2^(2*n) * 2^n := by gcongr; exact poly_le_pow n hn
      _ = 2^(3*(N/2)) := by rw [←pow_add]; congr 1; dsimp [n]; omega
  let err := targetIntegral s - (eulerQ s N:ℝ)
  have lower := scaled_lower s N (by omega)
  change 1/(2*(N+1:ℝ)) ≤ 2^N*err at lower
  have c : 0 < 2*((N:ℝ)+1) := by positivity
  have one := (div_le_iff₀ c).mp lower
  have ep : 0 ≤ err := by
    by_contra! bad
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity : (0:ℝ)<2^N) bad) c
    linarith
  have cast : (2:ℝ)^N * (2*((N:ℝ)+1)*N) ≤ ((eulerQ s N).den:ℝ) := by exact_mod_cast cost
  calc
    (N:ℝ) ≤ N*((2:ℝ)^N*err*(2*(N+1))) := by simpa using mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) N)
    _ = ((2:ℝ)^N*(2*((N:ℝ)+1)*N))*err := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cast ep

theorem reduced_forms_diverge {s : ℕ} (hs : 6≤s) :
    Tendsto (fun N : ℕ => ((eulerQ s N).den:ℝ) *
      ((1-2/(2:ℝ)^s)*OddZetaTail.series s - (eulerQ s N:ℝ))) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_reduced_error hs] with N hN
  simpa only [integral_eq_eta (show 1<s by omega),eta_eq_zeta_factor (show 1<s by omega)] using hN

#print axioms denominator_exp
#print axioms reduced_forms_diverge
end OddZetaEuler
