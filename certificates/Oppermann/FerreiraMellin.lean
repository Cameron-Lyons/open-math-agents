import PrimeHalfPole
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! Ferreira's prime exponential sum at λ = 1/2 on the positive real axis.
Its Mellin transform on Re(z)>1 is the function continued in PrimeHalfPole. -/
namespace FerreiraMellin
open Complex Set
noncomputable section

def freq (p : Nat.Primes) : ℝ := Real.sqrt (p : ℝ)
def amp (p : Nat.Primes) : ℝ := Real.log (p : ℝ) / (2 * freq p)
def term (p : Nat.Primes) (t : ℝ) : ℂ := (amp p : ℂ) * Real.exp (-freq p * t)
def tau (t : ℝ) : ℂ := ∑' p, term p t

theorem freq_pos (p : Nat.Primes) : 0 < freq p :=
  Real.sqrt_pos.2 (by exact_mod_cast p.prop.pos)

theorem freq_sq (p : Nat.Primes) : freq p ^ 2 = (p : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem amp_nonneg (p : Nat.Primes) : 0 ≤ amp p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_le))
    (mul_nonneg (by norm_num) (freq_pos p).le)

theorem weighted (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => ‖(amp p : ℂ)‖ / freq p ^ σ) := by
  have h := (PrimePowerTail.log_sum ((1+σ)/2) (by linarith)).mul_left (1/2 : ℝ)
  apply h.congr
  intro p
  have hp := freq_pos p
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (amp_nonneg p)]
  dsimp only [amp]
  rw [← freq_sq p, ← Real.rpow_natCast_mul hp.le]
  rw [show (2:ℕ) * -((1+σ)/2) = -(1+σ) by push_cast; ring,
    Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one]
  ring

theorem norm_term (p : Nat.Primes) (t : ℝ) :
    ‖term p t‖ = ‖(amp p : ℂ)‖ * Real.exp (-freq p * t) := by
  simp only [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem sum_at (t : ℝ) (ht : 0 < t) : Summable (fun p => term p t) := by
  apply Summable.of_norm
  apply ((weighted 2 (by norm_num)).mul_right (2 / t^2)).of_nonneg_of_le
    (fun p => norm_nonneg _)
  intro p
  rw [norm_term]
  have hp := freq_pos p
  have bound := Real.pow_div_factorial_le_exp _ (mul_pos hp ht).le 2
  norm_num at bound
  have est : Real.exp (-freq p * t) ≤ 2 / ((freq p*t)^2) := by
    rw [neg_mul, Real.exp_neg, le_div_iff₀ (sq_pos_of_pos (mul_pos hp ht)), ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
    linarith
  calc
    _ ≤ ‖(amp p : ℂ)‖ * (2 / ((freq p*t)^2)) :=
      mul_le_mul_of_nonneg_left est (norm_nonneg _)
    _ = _ := by norm_num [Real.rpow_two, mul_pow]; ring

theorem power (p : Nat.Primes) (z : ℂ) :
    (p.val : ℂ) ^ ((1+z)/2) = (freq p : ℂ) * (freq p : ℂ)^z := by
  have hp := freq_pos p
  have hsq : (freq p : ℂ)^2 = (p.val : ℂ) := by exact_mod_cast freq_sq p
  rw [← hsq, ← Complex.cpow_nat_mul' (n:=2)
    (by rw [Complex.arg_ofReal_of_nonneg hp.le]; simpa using Real.pi_pos)
    (by rw [Complex.arg_ofReal_of_nonneg hp.le]; simpa using Real.pi_pos.le)]
  rw [show ((2 : ℕ):ℂ)*((1+z)/2) = 1+z by push_cast; ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp.ne'), Complex.cpow_one]

theorem transform (z : ℂ) (hz : 1 < z.re) :
    mellin tau z = Gamma z * PrimeLayerFormula.continued ((1+z)/2) / 2 := by
  have hs := hasSum_mellin (a:=fun p => (amp p:ℂ)) (p:=freq) (s:=z)
    (F:=tau) (fun p => Or.inr (freq_pos p)) (by linarith)
    (fun t ht => (sum_at t ht).hasSum) (weighted _ hz)
  have h : 1 < ((1+z)/2).re := by rw [Complex.div_ofNat_re]; simp; linarith
  rw [← hs.tsum_eq, ← PrimeLayerFormula.agrees _ h, PrimeLayerFormula.phi,
    PrimeLayerFormula.as_prime_sum]
  simp only [Nat.zero_add, Nat.cast_one, one_mul]
  rw [show Gamma z * (∑' p : Nat.Primes, (Real.log (p:ℝ):ℂ) /
      (p.val:ℂ)^((1+z)/2)) / 2 = Gamma z/2 *
      (∑' p : Nat.Primes, (Real.log (p:ℝ):ℂ) / (p.val:ℂ)^((1+z)/2)) by ring,
    ← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [power, amp, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

#print axioms sum_at
#print axioms transform
end
end FerreiraMellin
