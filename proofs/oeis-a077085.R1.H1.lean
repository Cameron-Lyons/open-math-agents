import OMAReductions.R_oeis_a077085_R1

/-! All 41 starting values for the phi(sigma + phi) iteration reach 12960.
The certificate gives a hitting time for each seed. Euler's product and the
prime-power divisor-sum formula keep the individual iterations small. -/

open ArithmeticFunction Function OMA.S_oeis_a077085

private def phi (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1)

private def divisorSum (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j

private theorem phi_eq (n : ℕ) : phi n = n.totient := by
  by_cases h : n = 0
  · simp [h, phi]
  · simp only [phi, if_neg h, Nat.totient_eq_prod_factorization h,
      Nat.prod_factorization_eq_prod_primeFactors]

private theorem divisorSum_eq (n : ℕ) : divisorSum n = sigma 1 n := by
  by_cases h : n = 0
  · simp [h, divisorSum]
  · simp only [divisorSum, if_neg h, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul h,
      mul_one]

private def step (n : ℕ) : ℕ := phi (divisorSum n + phi n)

private theorem step_eq : step = f := by
  funext n
  simp [step, f, phi_eq, divisorSum_eq]

private def hits : ℕ → ℕ
  | 960 | 1136 => 5
  | 624 | 822 | 841 | 852 | 924 | 1032 | 1065 => 6
  | 534 | 556 | 580 | 702 | 738 | 740 | 784 | 789 | 823 | 853 | 912 | 916 | 931 | 938 | 962 | 1033 | 1098 | 1126 => 7
  | 557 | 710 | 739 | 748 | 900 | 913 => 8
  | 1092 => 12
  | 1029 | 1034 | 1089 | 1093 => 13
  | 961 | 1020 => 14
  | 1021 => 15
  | _ => 0

private def seeds : Finset ℕ := {534, 556, 557, 580, 624, 702, 710, 738, 739, 740, 748, 784,
      789, 822, 823, 841, 852, 853, 900, 912, 913, 916, 924, 931, 938,
      960, 961, 962, 1020, 1021, 1029, 1032, 1033, 1034, 1065, 1089,
      1092, 1093, 1098, 1126, 1136}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ x ∈ seeds, hits x ≤ 15 ∧ step^[hits x] x = 12960 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a077085_R1.H1 := by
  intro x hx
  obtain ⟨bound, reached⟩ := checked x hx
  exact ⟨hits x, bound, step_eq ▸ reached⟩
