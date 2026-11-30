import ShellGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A lower bound on the whole product of primes in the Bertrand interval.
The logarithmic loss from small prime powers is sublinear. -/
namespace OddZetaEuler
open Filter Real Finset
open scoped Topology

theorem shell_positive (n : ℕ) : 0 < shellProduct n :=
  Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos

private theorem overhead : ∀ᶠ n : ℕ in atTop,
    Real.log n + (Nat.sqrt (2*n):ℝ)*Real.log (2*(n:ℝ)) ≤ (Real.log 2 / 6)*n := by
  have L : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound (by positivity : 0 < Real.log 2/24)
  have growth : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [growth.eventually h,eventually_ge_atTop 1] with n hn hn1
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn1
  let t : ℝ := 2*n
  have t1 : 1≤t := by dsimp [t]; linarith
  have tl : 0 ≤ Real.log t := Real.log_nonneg t1
  have root1 : 1≤Real.sqrt t := by rw [Real.one_le_sqrt]; exact t1
  have root : Real.sqrt t ^2 = t := Real.sq_sqrt (by linarith)
  have logb : Real.log t ≤ Real.log 2/24 * Real.sqrt t := by
    change ‖Real.log t‖ ≤ _*‖t^((1:ℝ)/2)‖ at hn
    rw [←Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg tl,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg t)] at hn
    exact hn
  have sn : (Nat.sqrt (2*n) : ℝ) ≤ Real.sqrt t := by
    simpa [t] using (Real.nat_sqrt_le_real_sqrt (a:=2*n))
  have ln : Real.log n ≤ Real.log t := Real.log_le_log (by positivity) (by dsimp [t]; linarith)
  calc
    _ ≤ 2 * (Real.sqrt t * Real.log t) := by
      change Real.log n + _ * Real.log t ≤ _
      nlinarith [mul_nonneg (sub_nonneg.mpr sn) tl,mul_nonneg (sub_nonneg.mpr root1) tl]
    _ ≤ 2 * (Real.sqrt t * (Real.log 2/24 * Real.sqrt t)) := by gcongr
    _ = _ := by change _ = Real.log 2/6 * (n:ℝ); nlinarith [show t = 2*n by rfl,root,congrArg (fun x : ℝ => Real.log 2 * x) root]

theorem shell_log_lower : ∀ᶠ n : ℕ in atTop, (n:ℝ) * (Real.log 2/2) ≤ Real.log (shellProduct n) := by
  filter_upwards [overhead,eventually_ge_atTop 4] with n small hn
  have bn := (Nat.four_pow_lt_mul_centralBinom n (by omega)).le.trans
    (Nat.mul_le_mul_left n (central_binomial_shell n (by omega)))
  have cast : (4:ℝ)^n ≤ (n:ℝ)*(((2*(n:ℝ))^(Nat.sqrt (2*n))*4^(2*n/3))*(shellProduct n:ℝ)) := by
    exact_mod_cast bn
  have nz : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have sp : (0:ℝ)<shellProduct n := by exact_mod_cast shell_positive n
  have logbound := Real.log_le_log (by positivity) cast
  rw [Real.log_mul nz.ne' (by positivity),Real.log_mul (by positivity) sp.ne',
    Real.log_mul (pow_ne_zero _ (by positivity : 2*(n:ℝ)≠0)) (pow_ne_zero _ (by norm_num : (4:ℝ)≠0))] at logbound
  simp only [Real.log_pow] at logbound
  have logfour : Real.log 4 = 2*Real.log 2 := by
    calc
      Real.log 4 = Real.log ((2:ℝ)^2) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [logfour] at logbound
  have nd : ((2*n/3:ℕ):ℝ) * 3 ≤ 2*n := by exact_mod_cast Nat.div_mul_le_self (2*n) 3
  have L : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr nd) L]

#print axioms shell_log_lower
end OddZetaEuler
