import OMAReductions.R_Erdos396_erdos_396_R17
import Mathlib

/-!
Proof of `Erdos396.erdos_396.R17.H1`: exact Erdős–Graham quadratic-band criterion
(`p ∣ n.centralBinom ↔ p ^ 2 ≤ 2 * (n - i)`) for primes `p > 2 * i` dividing `n - i < p ^ 2`,
proved via Legendre's `p`-adic factorial valuation up to `p ^ 2`.
-/

namespace OMA_Erdos396_R17_H1

open Finset

theorem h1_proof : OMA.R_Erdos396_erdos_396_R17.H1 := by
  intro p n i hp hin h2i hdvd hlt
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := hdvd
  have hqp : q < p := by
    have h1 : p * q < p * p := by
      calc
        p * q = n - i := hq.symm
        _ < p ^ 2 := hlt
        _ = p * p := sq p
    exact Nat.lt_of_mul_lt_mul_left h1
  have hn_eq : n = p * q + i := by omega
  by_cases hn0 : n = 0
  · subst hn0
    have hi0 : i = 0 := by omega
    subst hi0
    have hp2 : 2 ≤ p := hp.two_le
    have hpsq : 0 < p ^ 2 := by positivity
    simp only [Nat.centralBinom_zero, Nat.sub_zero, mul_zero]
    constructor
    · intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · intro h; omega
  · have h2n_ne : 2 * n ≠ 0 := by omega
    have hp2 : 2 ≤ p := hp.two_le
    have hsub : p * (p - 1) + p = p * p := by
      zify [show 1 ≤ p by omega]
      ring
    have hn_lt_p3 : n < p ^ 3 := by
      have h1 : n < p ^ 2 := by nlinarith
      have h2 : p ^ 2 < p ^ 3 := by nlinarith
      omega
    have h2n_lt_p3 : 2 * n < p ^ 3 := by
      have h1 : 2 * n = 2 * p * q + 2 * i := by rw [hn_eq]; ring
      have hqle : q ≤ p - 1 := by omega
      have h2 : 2 * p * q + 2 * i < 2 * p * (p - 1) + p := by nlinarith
      have h3 : 2 * p * (p - 1) + p ≤ p ^ 3 := by nlinarith [sq p, pow_succ p 2]
      omega
    have hlog_n : Nat.log p n < 3 := Nat.log_lt_of_lt_pow hn0 hn_lt_p3
    have hlog_2n : Nat.log p (2 * n) < 3 := Nat.log_lt_of_lt_pow h2n_ne h2n_lt_p3
    have hval_n : padicValNat p n.factorial = n / p + n / p ^ 2 := by
      rw [padicValNat_factorial hlog_n]
      have : Finset.Ico 1 3 = {1, 2} := by decide
      rw [this, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one]
    have hval_2n : padicValNat p (2 * n).factorial = (2 * n) / p + (2 * n) / p ^ 2 := by
      rw [padicValNat_factorial hlog_2n]
      have : Finset.Ico 1 3 = {1, 2} := by decide
      rw [this, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one]
    have hch : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have heq : 2 * n - n = n := by omega
      rw [heq] at h
      simpa [Nat.centralBinom_eq_two_mul_choose, mul_assoc] using h
    have hval_cb :
        padicValNat p n.centralBinom + 2 * padicValNat p n.factorial =
          padicValNat p (2 * n).factorial := by
      have h1 := congrArg (padicValNat p) hch
      rw [padicValNat.mul (Nat.centralBinom_pos n).ne'
            (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
          padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at h1
      omega
    have hdiv_np : n / p = q := by
      rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hdiv_np2 : n / p ^ 2 = 0 := Nat.div_eq_of_lt (by nlinarith)
    have hdiv_2np : (2 * n) / p = 2 * q := by
      have h2eq : 2 * n = p * (2 * q) + 2 * i := by rw [hn_eq]; ring
      rw [h2eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h2i, add_zero]
    have hval_eq : padicValNat p n.centralBinom = (2 * n) / p ^ 2 := by
      rw [hval_n, hval_2n, hdiv_np, hdiv_np2, hdiv_2np] at hval_cb
      omega
    have hdvd_iff : p ∣ n.centralBinom ↔ 1 ≤ (2 * n) / p ^ 2 := by
      have h := padicValNat_dvd_iff_le (p := p) (n := 1) (Nat.centralBinom_pos n).ne'
      simpa [pow_one, hval_eq] using h
    rw [hdvd_iff, Nat.le_div_iff_mul_le (by positivity), one_mul]
    constructor
    · intro hle
      have h2q_ge_p : p ≤ 2 * q := by
        by_contra hlt2q
        have hle1 : 2 * q ≤ p - 1 := by omega
        have h2pq : 2 * (p * q) ≤ p * (p - 1) := by
          calc
            2 * (p * q) = p * (2 * q) := by ring
            _ ≤ p * (p - 1) := Nat.mul_le_mul_left p hle1
        have h2n_lt : 2 * n < p ^ 2 := by
          rw [sq, ← hsub]
          omega
        omega
      rw [hq, sq]
      calc
        p * p ≤ p * (2 * q) := Nat.mul_le_mul_left p h2q_ge_p
        _ = 2 * (p * q) := by ring
    · intro hle
      omega

end OMA_Erdos396_R17_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R17.H1 :=
  OMA_Erdos396_R17_H1.h1_proof
