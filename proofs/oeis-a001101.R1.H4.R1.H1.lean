import OMAReductions.R_oeis_a001101_R1_H4_R1

/-!
# Proof of Step H1 of `oeis-a001101.R1.H4.R1`

Transfers the pure-`ℕ` counting lower bound
`x ≤ k * Nat.count IsMoran x * (Nat.log 2 x) ^ 2` to the eventual real lower
bound `c ≤ (Nat.count IsMoran x : ℝ) * Real.log x ^ 2 / x` with
`c = (Real.log 2) ^ 2 / k > 0`.
-/

namespace OMA.ProofOeisA001101R1H4R1H1

open Filter OMA.S_oeis_a001101
open scoped Classical

theorem prove_h1 : OMA.R_oeis_a001101_R1_H4_R1.H1 := by
  rintro ⟨k, N, hk1, hN⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  refine ⟨(Real.log 2) ^ 2 / (k : ℝ), by positivity, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨max N 2, fun x hx => ?_⟩
  have hxN : N ≤ x := le_trans (le_max_left N 2) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right N 2) hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have : 0 < x := by omega
    exact_mod_cast this
  have hpow : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hpow_real : ((2 : ℝ) ^ Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast hpow
  have hlog_le : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow_real
    rwa [Real.log_pow] at h
  have hsq_le : (Nat.log 2 x : ℝ) ^ 2 * (Real.log 2) ^ 2 ≤ Real.log (x : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) * Real.log 2 := by positivity
    nlinarith
  have hnat : (x : ℝ) ≤ (k : ℝ) * (Nat.count IsMoran x : ℝ) * (Nat.log 2 x : ℝ) ^ 2 := by
    exact_mod_cast hN x hxN
  have hmul1 :
      (x : ℝ) * (Real.log 2) ^ 2 ≤
        ((k : ℝ) * (Nat.count IsMoran x : ℝ)) * ((Nat.log 2 x : ℝ) ^ 2 * (Real.log 2) ^ 2) := by
    have := mul_le_mul_of_nonneg_right hnat (sq_nonneg (Real.log 2))
    linarith
  have hmul2 :
      ((k : ℝ) * (Nat.count IsMoran x : ℝ)) * ((Nat.log 2 x : ℝ) ^ 2 * (Real.log 2) ^ 2) ≤
        ((k : ℝ) * (Nat.count IsMoran x : ℝ)) * Real.log (x : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le (by positivity)
  have hcomb :
      (Real.log 2) ^ 2 / (k : ℝ) * (x : ℝ) ≤ (Nat.count IsMoran x : ℝ) * Real.log (x : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
    linarith
  exact (le_div_iff₀ hxpos).mpr hcomb

end OMA.ProofOeisA001101R1H4R1H1

theorem OMA.solution : OMA.R_oeis_a001101_R1_H4_R1.H1 :=
  OMA.ProofOeisA001101R1H4R1H1.prove_h1
